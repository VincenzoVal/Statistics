"use strict";

/* =====================================================================
   HMWK 8 - Correlation, the Two Regression Lines and Independence.
   Exercise 1: Pearson correlation, least-squares lines of Y on X and of X on Y,
               check of r = sign(b) * sqrt(b * b') on any dataset of two variables.
   Exercise 2: independence implies uncorrelatedness; simulation of an independent
               model and of a dependent but uncorrelated model.
   Pure JavaScript, no external libraries.
   ===================================================================== */


/* ---------------------------------------------------------------------
   1. Mathematical helpers
   --------------------------------------------------------------------- */

// Seeded pseudo-random generator, uniform in [0, 1)
function mulberry32(seed) {
  let a = seed | 0;
  return () => {
    a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Standard normal generator (Box-Muller, the second value of each pair is cached)
function normalGen(rng) {
  let spare = null;
  return () => {
    if (spare !== null) { const s = spare; spare = null; return s; }
    let u = rng(); while (u === 0) u = rng();
    const v = rng(), r = Math.sqrt(-2 * Math.log(u)), ang = 2 * Math.PI * v;
    spare = r * Math.sin(ang);
    return r * Math.cos(ang);
  };
}

// Sample mean and standard deviation (divisor m - 1)
function meanSd(arr) {
  const m = arr.length;
  let mu = 0;
  for (let i = 0; i < m; i++) mu += arr[i];
  mu /= m;
  let ss = 0;
  for (let i = 0; i < m; i++) ss += (arr[i] - mu) * (arr[i] - mu);
  return { mean: mu, sd: Math.sqrt(ss / (m - 1)) };
}

// Pearson correlation (two passes, centred sums)
function corr(x, y) {
  const n = x.length;
  let mx = 0, my = 0;
  for (let i = 0; i < n; i++) { mx += x[i]; my += y[i]; }
  mx /= n; my /= n;
  let sxx = 0, syy = 0, sxy = 0;
  for (let i = 0; i < n; i++) {
    const u = x[i] - mx, v = y[i] - my;
    sxx += u * u; syy += v * v; sxy += u * v;
  }
  return sxy / Math.sqrt(sxx * syy);
}

/* ---------------------------------------------------------------------
   2. Generic chart: lines, markers, bars, vertical lines, log axes
   --------------------------------------------------------------------- */

function niceStep(range, target) {
  const raw = range / target, p = Math.pow(10, Math.floor(Math.log10(raw))), f = raw / p;
  return (f < 1.5 ? 1 : f < 3 ? 2 : f < 7 ? 5 : 10) * p;
}
function linTicks(lo, hi) {
  const st = niceStep(hi - lo, 5), out = [];
  for (let v = Math.ceil(lo / st - 1e-9) * st; v <= hi + st * 1e-9; v += st) out.push(Math.abs(v) < st * 1e-9 ? 0 : v);
  return out;
}
function logTicks(lo, hi) {
  const e0 = Math.ceil(Math.log10(lo) - 1e-9), e1 = Math.floor(Math.log10(hi) + 1e-9), out = [];
  for (let e = e0; e <= e1; e++) out.push(Math.pow(10, e));
  return out;
}
const tickLabel = (v) => {
  if (v === 0) return "0";
  const a = Math.abs(v);
  return a >= 1e5 || a < 1e-3 ? v.toExponential(0) : String(Number(v.toPrecision(3)));
};

function plot(canvas, o) {
  const W = Number(canvas.dataset.w || canvas.width), H = Number(canvas.dataset.h || canvas.height);
  canvas.dataset.w = W; canvas.dataset.h = H;
  const dpr = window.devicePixelRatio || 1;
  canvas.width = Math.round(W * dpr); canvas.height = Math.round(H * dpr);
  const ctx = canvas.getContext("2d");
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  const okv = (v, lg) => Number.isFinite(v) && (!lg || v > 0);
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  const touch = (x, y) => {
    if (!okv(x, o.xlog) || !okv(y, o.ylog)) return;
    if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
  };
  for (const s of o.series) {
    if (s.pts) for (const p of s.pts) touch(p[0], p[1]);
    if (s.bars) for (const b of s.bars) { touch(b[0], b[2]); touch(b[1], 0); }
  }
  if (o.xmin !== undefined) x0 = o.xmin;
  if (o.xmax !== undefined) x1 = o.xmax;
  if (o.ymin !== undefined) y0 = o.ymin;
  if (o.ymax !== undefined) y1 = o.ymax;
  if (!(x1 > x0)) { if (o.xlog) { x0 /= 2; x1 *= 2; } else { x0 -= 1; x1 += 1; } }
  if (!(y1 > y0)) { if (o.ylog) { y0 /= 2; y1 *= 2; } else { y0 -= 1; y1 += 1; } }
  if (o.ymin === undefined) { if (o.ylog) y0 /= 1.5; else y0 -= (y1 - y0) * 0.06; }
  if (o.ymax === undefined) { if (o.ylog) y1 *= 1.5; else y1 += (y1 - y0) * 0.06; }

  // legend layout
  ctx.font = "11px sans-serif";
  const items = o.series.filter((s) => s.name);
  const rows = [[]];
  let rowW = 0;
  for (const s of items) {
    const w = 26 + ctx.measureText(s.name).width + 14;
    if (rowW + w > W - 24 && rows[rows.length - 1].length) { rows.push([]); rowW = 0; }
    rows[rows.length - 1].push([s, w]); rowW += w;
  }
  const L = 68, R = 38, T = 34, B = 46 + rows.length * 17;   // symmetric enough to keep the plot centred in the canvas
  const pw = W - L - R, ph = H - T - B;
  const tx = o.xlog ? Math.log10 : (v) => v, ty = o.ylog ? Math.log10 : (v) => v;
  const X = (v) => L + ((tx(v) - tx(x0)) / (tx(x1) - tx(x0))) * pw;
  const Y = (v) => T + ph - ((ty(v) - ty(y0)) / (ty(y1) - ty(y0))) * ph;

  ctx.clearRect(0, 0, W, H);
  ctx.fillStyle = "#ffffff"; ctx.fillRect(0, 0, W, H);
  ctx.fillStyle = "#212529"; ctx.font = "bold 13px sans-serif"; ctx.textAlign = "left"; ctx.textBaseline = "alphabetic";
  ctx.fillText(o.title || "", L, 20);

  // grid and tick labels
  ctx.font = "10px sans-serif";
  const xt = o.xlog ? logTicks(x0, x1) : linTicks(x0, x1), yt = o.ylog ? logTicks(y0, y1) : linTicks(y0, y1);
  ctx.lineWidth = 1;
  ctx.textAlign = "center";
  for (const v of xt) {
    ctx.strokeStyle = "#f1f3f5"; ctx.beginPath(); ctx.moveTo(X(v), T); ctx.lineTo(X(v), T + ph); ctx.stroke();
    ctx.fillStyle = "#6c757d"; ctx.fillText(tickLabel(v), X(v), T + ph + 14);
  }
  ctx.textAlign = "right";
  for (const v of yt) {
    ctx.strokeStyle = "#f1f3f5"; ctx.beginPath(); ctx.moveTo(L, Y(v)); ctx.lineTo(L + pw, Y(v)); ctx.stroke();
    ctx.fillStyle = "#6c757d"; ctx.fillText(tickLabel(v), L - 6, Y(v) + 3);
  }
  ctx.strokeStyle = "#adb5bd";
  ctx.beginPath(); ctx.moveTo(L, T); ctx.lineTo(L, T + ph); ctx.lineTo(L + pw, T + ph); ctx.stroke();
  ctx.fillStyle = "#495057"; ctx.font = "11px sans-serif"; ctx.textAlign = "center";
  if (o.xlabel) ctx.fillText(o.xlabel, L + pw / 2, T + ph + 32);
  if (o.ylabel) { ctx.save(); ctx.translate(14, T + ph / 2); ctx.rotate(-Math.PI / 2); ctx.fillText(o.ylabel, 0, 0); ctx.restore(); }

  // data (clipped to the plot area)
  ctx.save();
  ctx.beginPath(); ctx.rect(L, T, pw, ph); ctx.clip();
  for (const s of o.series) {
    ctx.globalAlpha = s.alpha ?? 1;
    if (s.pts) {
      ctx.strokeStyle = s.color; ctx.fillStyle = s.color; ctx.lineWidth = s.width ?? 1.5;
      ctx.setLineDash(s.dash ? [6, 4] : []);
      if (s.line !== false) {
        ctx.beginPath();
        let pen = false;
        for (const p of s.pts) {
          if (!okv(p[0], o.xlog) || !okv(p[1], o.ylog)) { pen = false; continue; }
          if (pen) ctx.lineTo(X(p[0]), Y(p[1])); else { ctx.moveTo(X(p[0]), Y(p[1])); pen = true; }
        }
        ctx.stroke();
      }
      ctx.setLineDash([]);
      if (s.markers) for (const p of s.pts) if (okv(p[0], o.xlog) && okv(p[1], o.ylog)) { ctx.beginPath(); ctx.arc(X(p[0]), Y(p[1]), s.size ?? 3, 0, Math.PI * 2); ctx.fill(); }
    }
  }
  ctx.globalAlpha = 1;
  ctx.restore();

  // legend
  ctx.font = "11px sans-serif"; ctx.textAlign = "left";
  rows.forEach((row, ri) => {
    let lx = L, ly = H - 8 - (rows.length - 1 - ri) * 17;
    for (const [s, w] of row) {
      ctx.strokeStyle = s.color; ctx.fillStyle = s.color; ctx.lineWidth = 2;
      ctx.setLineDash(s.dash ? [5, 3] : []);
      ctx.beginPath(); ctx.moveTo(lx, ly - 4); ctx.lineTo(lx + 18, ly - 4); ctx.stroke();
      ctx.setLineDash([]);
      if (s.markers) { ctx.beginPath(); ctx.arc(lx + 9, ly - 4, 3, 0, Math.PI * 2); ctx.fill(); }
      ctx.fillStyle = "#212529"; ctx.fillText(s.name, lx + 24, ly);
      lx += w;
    }
  });
}

const fnColor = (j) => `hsl(${(j * 47) % 360}, 60%, 42%)`;
const PAL = { main: "#2c3e50", green: "#18bc9c", red: "#e74c3c", orange: "#e67e22", blue: "#7fb3d5" };

const $ = (id) => document.getElementById(id);
const tick = () => new Promise((r) => setTimeout(r, 0));
const showMsg = (id, msg) => { const e = $(id); e.textContent = msg; e.classList.remove("d-none"); };
const hideMsg = (id) => $(id).classList.add("d-none");
const fmtInt = (v) => Math.round(v).toLocaleString("en-US");

// Number with about d significant digits, in plain or exponential notation
const g = (v, d = 4) => {
  if (v === null || v === undefined || Number.isNaN(v)) return "n/a";
  if (!Number.isFinite(v)) return v > 0 ? "&infin;" : "&minus;&infin;";
  if (v === 0) return "0";
  const a = Math.abs(v);
  return a >= 1e5 || a < 1e-3 ? v.toExponential(d > 4 ? d - 1 : 2) : String(Number(v.toPrecision(d)));
};
const ge = (v) => (v === null || !Number.isFinite(v) ? "n/a" : v === 0 ? "0" : v.toExponential(2)); // errors
const f6 = (v) => (Number.isFinite(v) ? v.toFixed(6) : "n/a");                                       // values to compare

function table(headers, rows, cls = "") {
  const head = headers.map((h) => `<th>${h}</th>`).join("");
  const body = rows.map((r) => `<tr>${r.map((c) => `<td>${c}</td>`).join("")}</tr>`).join("");
  return `<div class="table-responsive"><table class="table table-sm table-striped align-middle mb-0 ${cls}">` +
         `<thead><tr>${head}</tr></thead><tbody>${body}</tbody></table></div>`;
}


/* ---------------------------------------------------------------------
   3. Computations
   --------------------------------------------------------------------- */

/* ---- Exercise 1: datasets ---- */

// Anscombe's quartet (R package datasets)
const ANS_X = [10, 8, 13, 9, 11, 14, 6, 4, 12, 7, 5];
const ANSCOMBE = {
  ans1: { x: ANS_X, y: [8.04, 6.95, 7.58, 8.81, 8.33, 9.96, 7.24, 4.26, 10.84, 4.82, 5.68] },
  ans2: { x: ANS_X, y: [9.14, 8.14, 8.74, 8.77, 9.26, 8.10, 6.13, 3.10, 9.13, 7.26, 4.74] },
  ans3: { x: ANS_X, y: [7.46, 6.77, 12.74, 7.11, 7.81, 8.84, 6.08, 5.39, 8.15, 6.42, 5.73] },
  ans4: { x: [8, 8, 8, 8, 8, 8, 8, 19, 8, 8, 8], y: [6.58, 5.76, 7.71, 8.84, 8.47, 7.04, 5.25, 12.50, 5.56, 7.91, 6.89] },
};
const PRESET_NAMES = {
  normal: "Bivariate normal", quad: "Quadratic relation", ans1: "Anscombe I", ans2: "Anscombe II",
  ans3: "Anscombe III", ans4: "Anscombe IV", custom: "Custom",
};

// Simulated datasets, rounded to 4 decimals so that the text box shows exactly the data that are analysed
const round4 = (v) => Math.round(v * 1e4) / 1e4;
function simulateDataset(kind, seed, n, rho) {
  // separate streams, so that the two simulated datasets do not share the same x values
  const z = normalGen(mulberry32(kind === "normal" ? seed : (seed ^ 0x5BD1E995) >>> 0)), x = [], y = [];
  for (let i = 0; i < n; i++) {
    const z1 = z(), z2 = z();
    if (kind === "normal") { x.push(round4(5 + 2 * z1)); y.push(round4(10 + 3 * (rho * z1 + Math.sqrt(1 - rho * rho) * z2))); }
    else { x.push(round4(z1)); y.push(round4(z1 * z1 + 0.5 * z2)); }
  }
  return { x, y };
}

function presetData(key, cfg) {
  if (key === "normal" || key === "quad") return simulateDataset(key, cfg.seed, cfg.n, cfg.rho);
  return ANSCOMBE[key];
}

// Population values of the simulated models (null when not applicable)
function populationValues(key, rho) {
  if (key === "normal") return { mx: 5, my: 10, sx: 2, sy: 3, sxy: 6 * rho, r: rho, b: 1.5 * rho, a: 10 - 7.5 * rho, bp: (2 / 3) * rho, ap: 5 - (20 / 3) * rho };
  if (key === "quad") return { mx: 0, my: 1, sx: 1, sy: 1.5, sxy: 0, r: 0, b: 0, a: 1, bp: 0, ap: 0 };
  return null;
}

const toText = (d) => d.x.map((v, i) => `${v}, ${d.y[i]}`).join("\n");

// Parse "x, y" pairs; returns an error string or { x, y }
function parseData(text) {
  const x = [], y = [];
  const lines = text.split(/\r?\n/);
  for (let k = 0; k < lines.length; k++) {
    const line = lines[k].trim();
    if (line === "" || line.startsWith("#")) continue;
    const tok = line.split(/[\s,;]+/).filter((t) => t !== "");
    if (tok.length !== 2) return `Line ${k + 1}: expected exactly two numbers (x and y), found ${tok.length}. Use a dot as decimal separator.`;
    const a = Number(tok[0]), b = Number(tok[1]);
    if (!Number.isFinite(a) || !Number.isFinite(b)) return `Line ${k + 1}: "${line}" does not contain two valid numbers. Use a dot as decimal separator.`;
    x.push(a); y.push(b);
    if (x.length > 10000) return "The dataset has more than 10,000 pairs.";
  }
  if (x.length < 3) return "The dataset needs at least 3 pairs (x, y).";
  return { x, y };
}

/* ---- Exercise 1: both regression lines and the identities ---- */

function regress(x, y) {
  const n = x.length;
  let mx = 0, my = 0;
  for (let i = 0; i < n; i++) { mx += x[i]; my += y[i]; }
  mx /= n; my /= n;
  let Sxx = 0, Syy = 0, Sxy = 0;
  for (let i = 0; i < n; i++) {
    const u = x[i] - mx, v = y[i] - my;
    Sxx += u * u; Syy += v * v; Sxy += u * v;
  }
  if (!(Sxx > 0)) return null;
  if (!(Syy > 0)) return null;
  const r = Sxy / Math.sqrt(Sxx * Syy);
  const b = Sxy / Sxx, a = my - b * mx;            // Y on X: y = a + b x
  const bp = Sxy / Syy, ap = mx - bp * my;         // X on Y: x = a' + b' y
  let SSE = 0, SSR = 0, zxx = 0, zxy = 0;
  const sx = Math.sqrt(Sxx / (n - 1)), sy = Math.sqrt(Syy / (n - 1));
  for (let i = 0; i < n; i++) {
    const fit = a + b * x[i];
    SSE += (y[i] - fit) * (y[i] - fit);
    SSR += (fit - my) * (fit - my);
    const zx = (x[i] - mx) / sx, zy = (y[i] - my) / sy;
    zxx += zx * zx; zxy += zx * zy;
  }
  const gm = Math.sign(b) * Math.sqrt(b * bp);     // signed geometric mean of the regression coefficients
  return {
    n, mx, my, Sxx, Syy, Sxy, sx, sy, sxy: Sxy / (n - 1), r, a, b, ap, bp, gm,
    SSE, SSR, SST: Syy, R2: SSR / Syy, bz: zxy / zxx,
    angle: (Math.atan2(1 - r * r, 2 * Math.abs(r)) * 180) / Math.PI,   // angle between the lines in standard units
  };
}

// Random bivariate normal datasets for the identity check of Section 1.5
function randomBatch(seed, count = 1000) {
  const rng = mulberry32((seed ^ 0x9E3779B9) >>> 0), z = normalGen(rng), out = [];
  let maxGm = 0, maxProd = 0;
  for (let k = 0; k < count; k++) {
    const n = 5 + Math.floor(rng() * 196), rho = -0.99 + 1.98 * rng();
    const mx = -10 + 20 * rng(), my = -10 + 20 * rng(), sx = 0.1 + 9.9 * rng(), sy = 0.1 + 9.9 * rng();
    const x = new Float64Array(n), y = new Float64Array(n);
    for (let i = 0; i < n; i++) {
      const z1 = z(), z2 = z();
      x[i] = mx + sx * z1; y[i] = my + sy * (rho * z1 + Math.sqrt(1 - rho * rho) * z2);
    }
    const res = regress(x, y);
    if (!res) continue;
    maxGm = Math.max(maxGm, Math.abs(res.r - res.gm));
    maxProd = Math.max(maxProd, Math.abs(res.b * res.bp - res.r * res.r));
    out.push(res);
  }
  return { list: out, maxGm, maxProd };
}

/* ---- Exercise 2: independent model and dependent but uncorrelated model ---- */

const NS = [10, 30, 100, 300, 1000, 3000];
const VAR_B = 10.25 / 2.25;                   // asymptotic variance of sqrt(n) * r in model B
const R2_B = 2 / Math.sqrt(2 * 2.25);         // population corr(X^2, Y) in model B

// One sample of size n: model "A" (X ~ N(0,1), Y ~ Exp(1) independent) or "B" (Y = X^2 + 0.5 eps)
function sampleModel(model, n, z, rng, x, y, x2) {
  for (let i = 0; i < n; i++) {
    const xi = z();
    x[i] = xi; x2[i] = xi * xi;
    y[i] = model === "A" ? -Math.log(1 - rng()) : xi * xi + 0.5 * z();
  }
}

async function runIndependence(cfg) {
  const rng = mulberry32(cfg.seed), z = normalGen(rng), rows = [];
  for (const n of NS) {
    const x = new Float64Array(n), y = new Float64Array(n), x2 = new Float64Array(n), row = { n };
    for (const model of ["A", "B"]) {
      const r = new Float64Array(cfg.m), rq = new Float64Array(cfg.m);
      for (let k = 0; k < cfg.m; k++) {
        sampleModel(model, n, z, rng, x, y, x2);
        r[k] = corr(x, y); rq[k] = corr(x2, y);
      }
      const s = meanSd(r), sq = meanSd(rq);
      row[model] = { meanR: s.mean, sdR: s.sd, meanRq: sq.mean, sdRq: sq.sd };
    }
    rows.push(row);
    await tick();
  }
  // one sample of size 500 per model for the scatter plots
  const rng2 = mulberry32((cfg.seed + 1) >>> 0), z2 = normalGen(rng2), demo = {};
  for (const model of ["A", "B"]) {
    const n = 500, x = new Float64Array(n), y = new Float64Array(n), x2 = new Float64Array(n);
    sampleModel(model, n, z2, rng2, x, y, x2);
    demo[model] = { x, y, reg: regress(x, y) };
  }
  return { rows, demo };
}


/* ---------------------------------------------------------------------
   4. Rendering
   --------------------------------------------------------------------- */

const lineText = (c, s, v, w) => `${w} = ${g(c)} ${s < 0 ? "&minus;" : "+"} ${g(Math.abs(s))}&middot;${v}`;

// Scatter plot with both regression lines, axes fitted to the data
function plotWithLines(canvas, x, y, res, title, xlabel, ylabel) {
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (let i = 0; i < x.length; i++) { x0 = Math.min(x0, x[i]); x1 = Math.max(x1, x[i]); y0 = Math.min(y0, y[i]); y1 = Math.max(y1, y[i]); }
  const px = (x1 - x0) * 0.06, py = (y1 - y0) * 0.06;
  x0 -= px; x1 += px; y0 -= py; y1 += py;
  const pts = Array.from(x, (v, i) => [v, y[i]]);
  const yx = [[x0, res.a + res.b * x0], [x1, res.a + res.b * x1]];      // Y on X
  const xy = [[res.ap + res.bp * y0, y0], [res.ap + res.bp * y1, y1]];  // X on Y
  plot(canvas, {
    title, xlabel, ylabel, xmin: x0, xmax: x1, ymin: y0, ymax: y1,
    series: [
      { name: "data", color: PAL.blue, line: false, markers: true, size: x.length > 200 ? 2 : 3, alpha: 0.8, pts },
      { name: "Y on X", color: PAL.red, width: 2, pts: yx },
      { name: "X on Y", color: PAL.green, width: 2, pts: xy },
      { name: "(mean x, mean y)", color: PAL.main, line: false, markers: true, size: 5, pts: [[res.mx, res.my]] },
    ],
  });
}

function renderDataset(data, res, key, cfg) {
  const pop = populationValues(key, cfg.rho), hasPop = pop !== null;
  const P = (v) => (hasPop ? g(v) : "&ndash;");
  const popHead = hasPop ? "Population value" : "Population value (simulated data only)";

  $("statsTable").innerHTML = table(["Quantity", "Sample value", popHead], [
    ["Size n", fmtInt(res.n), "&ndash;"],
    ["Mean x&#772; / &mu;<sub>X</sub>", g(res.mx), P(pop && pop.mx)],
    ["Mean y&#772; / &mu;<sub>Y</sub>", g(res.my), P(pop && pop.my)],
    ["Standard deviation s<sub>x</sub> / &sigma;<sub>X</sub>", g(res.sx), P(pop && pop.sx)],
    ["Standard deviation s<sub>y</sub> / &sigma;<sub>Y</sub>", g(res.sy), P(pop && pop.sy)],
    ["Covariance s<sub>xy</sub> / Cov(X, Y)", g(res.sxy), P(pop && pop.sxy)],
    ["Correlation r / &rho;", g(res.r), P(pop && pop.r)],
  ], "compact");

  $("linesTable").innerHTML = table(
    ["Line", "Fitted equation", "Regression coefficient (slope)", "Intercept", "Slope in the (x, y) plane", "Population slope"], [
      ["Y on X (vertical deviations)", lineText(res.a, res.b, "x", "y"), `b = ${g(res.b)}`, `a = ${g(res.a)}`, g(res.b), P(pop && pop.b)],
      ["X on Y (horizontal deviations)", lineText(res.ap, res.bp, "y", "x"), `b&prime; = ${g(res.bp)}`, `a&prime; = ${g(res.ap)}`,
        res.bp === 0 ? "vertical" : g(1 / res.bp), P(pop && pop.bp)],
    ], "compact");

  const sst = res.SST, rows = [
    ["Correlation r = S<sub>xy</sub>/&radic;(S<sub>xx</sub>S<sub>yy</sub>)", f6(res.r), "&ndash;", "&ndash;"],
    ["Product of the coefficients b&middot;b&prime;", f6(res.b * res.bp), `r&sup2; = ${f6(res.r * res.r)}`, ge(Math.abs(res.b * res.bp - res.r * res.r))],
    ["Geometric mean &radic;(b&middot;b&prime;)", f6(Math.sqrt(res.b * res.bp)), `|r| = ${f6(Math.abs(res.r))}`, ge(Math.abs(Math.sqrt(res.b * res.bp) - Math.abs(res.r)))],
    ["Signed geometric mean sign(b)&middot;&radic;(b&middot;b&prime;)", f6(res.gm), `r = ${f6(res.r)}`, ge(Math.abs(res.gm - res.r))],
    ["Slope of z<sub>y</sub> on z<sub>x</sub>", f6(res.bz), `r = ${f6(res.r)}`, ge(Math.abs(res.bz - res.r))],
    ["Slope b from r: r&middot;s<sub>y</sub>/s<sub>x</sub>", f6(res.r * res.sy / res.sx), `b = ${f6(res.b)}`, ge(Math.abs(res.r * res.sy / res.sx - res.b))],
    ["R&sup2; = SSR/SST", f6(res.R2), `r&sup2; = ${f6(res.r * res.r)}`, ge(Math.abs(res.R2 - res.r * res.r))],
    ["SSR + SSE (SST = " + g(sst) + ")", g(res.SSR + res.SSE, 8), `SST = ${g(sst, 8)}`, ge(Math.abs(res.SSR + res.SSE - sst))],
    ["Minimum SSE", g(res.SSE, 8), `S<sub>yy</sub>(1 &minus; r&sup2;) = ${g(res.Syy * (1 - res.r * res.r), 8)}`, ge(Math.abs(res.SSE - res.Syy * (1 - res.r * res.r)))],
  ];
  $("checkTable").innerHTML = table(["Quantity", "Computed", "Should equal", "Absolute difference"], rows, "compact");

  plotWithLines($("cvScatter"), data.x, data.y, res, "Data and both regression lines", "x", "y");

  const zx = data.x.map((v) => (v - res.mx) / res.sx), zy = data.y.map((v) => (v - res.my) / res.sy);
  let L = 0;
  for (let i = 0; i < zx.length; i++) L = Math.max(L, Math.abs(zx[i]), Math.abs(zy[i]));
  L *= 1.08;
  plot($("cvStd"), {
    title: "Standard units", xlabel: "zₓ = (x − mean x) / sₓ", ylabel: "zᵧ = (y − mean y) / sᵧ",
    xmin: -L, xmax: L, ymin: -L, ymax: L,
    series: [
      { name: "data", color: PAL.blue, line: false, markers: true, size: zx.length > 200 ? 2 : 3, alpha: 0.8, pts: zx.map((v, i) => [v, zy[i]]) },
      { name: "zᵧ = r zₓ", color: PAL.red, width: 2, pts: [[-L, -res.r * L], [L, res.r * L]] },
      { name: "zₓ = r zᵧ", color: PAL.green, width: 2, pts: [[-res.r * L, -L], [res.r * L, L]] },
      { name: "diagonal zᵧ = zₓ", color: PAL.main, width: 1, dash: true, pts: [[-L, -L], [L, L]] },
    ],
  });

  // values quoted in the Discussion
  $("dR").textContent = res.r.toFixed(4);
  $("dLine").innerHTML = `${g(res.a)} ${res.b < 0 ? "&minus;" : "+"} ${g(Math.abs(res.b))}&middot;x`;
  $("dR2").textContent = (100 * res.R2).toFixed(1) + "%";
  $("dB").textContent = g(res.b);
  $("dBp").textContent = g(res.bp);
  $("dGm").textContent = res.gm.toFixed(6);
  $("dDiff").textContent = ge(Math.abs(res.gm - res.r));
}

function renderMulti(cfg, currentKey, currentRes, batch) {
  const rows = [];
  for (const key of ["normal", "quad", "ans1", "ans2", "ans3", "ans4"]) {
    const d = presetData(key, cfg), res = regress(d.x, d.y);
    rows.push([PRESET_NAMES[key] + (key === currentKey ? " (current)" : ""), fmtInt(res.n), f6(res.r), g(res.b), g(res.bp), f6(res.gm),
      ge(Math.abs(res.r - res.gm)), res.angle.toFixed(1) + "&deg;"]);
  }
  if (currentKey === "custom") {
    const res = currentRes;
    rows.push(["Custom (current)", fmtInt(res.n), f6(res.r), g(res.b), g(res.bp), f6(res.gm), ge(Math.abs(res.r - res.gm)), res.angle.toFixed(1) + "&deg;"]);
  }
  $("multiTable").innerHTML = table(
    ["Dataset", "n", "r", "b", "b&prime;", "sign(b)&radic;(b b&prime;)", "|r &minus; sign(b)&radic;(b b&prime;)|", "Angle between the lines (standard units)"], rows, "compact");
  $("multiNote").innerHTML =
    `Random datasets (${fmtInt(batch.list.length)}): largest |r &minus; sign(b)&radic;(b b&prime;)| = ${ge(batch.maxGm)}, largest |b b&prime; &minus; r&sup2;| = ${ge(batch.maxProd)}. ` +
    `The four Anscombe datasets have the same r and almost the same lines (y &asymp; 3 + 0.5x) although their scatter plots differ completely.`;

  plot($("cvIdentity"), {
    title: "r against the signed geometric mean", xlabel: "r", ylabel: "sign(b) √(b b′)", xmin: -1, xmax: 1, ymin: -1, ymax: 1,
    series: [
      { name: "random datasets", color: PAL.main, line: false, markers: true, size: 2, alpha: 0.7, pts: batch.list.map((r) => [r.r, r.gm]) },
      { name: "diagonal", color: PAL.red, width: 1.5, dash: true, pts: [[-1, -1], [1, 1]] },
    ],
  });
  const theory = [];
  for (let i = -200; i <= 200; i++) {
    const r = i / 200;
    theory.push([r, (Math.atan2(1 - r * r, 2 * Math.abs(r)) * 180) / Math.PI]);
  }
  plot($("cvAngle"), {
    title: "Angle between the two lines (standard units)", xlabel: "r", ylabel: "angle (degrees)", xmin: -1, xmax: 1, ymin: 0, ymax: 95,
    series: [
      { name: "tan θ = (1 − r²)/(2|r|)", color: PAL.red, width: 1.5, dash: true, pts: theory },
      { name: "random datasets", color: PAL.main, line: false, markers: true, size: 2, alpha: 0.7, pts: batch.list.map((r) => [r.r, r.angle]) },
    ],
  });
}

function renderIndependence(res, cfg) {
  const cell = (v, t) => `${g(v, 3)} <span class="text-muted">[${g(t, 3)}]</span>`;
  $("indTable").innerHTML = table(
    ["n", "A: mean r(X, Y)", "A: sd r(X, Y)", "A: mean r(X&sup2;, Y)", "B: mean r(X, Y)", "B: sd r(X, Y)", "B: mean r(X&sup2;, Y)"],
    res.rows.map((r) => [fmtInt(r.n),
      cell(r.A.meanR, 0), cell(r.A.sdR, 1 / Math.sqrt(r.n)), cell(r.A.meanRq, 0),
      cell(r.B.meanR, 0), cell(r.B.sdR, Math.sqrt(VAR_B / r.n)), cell(r.B.meanRq, R2_B)]), "compact");
  const se10 = res.rows[0].B.sdR / Math.sqrt(cfg.m);
  $("indNote").innerHTML =
    `Each row uses ${fmtInt(cfg.m)} samples per model. The Monte Carlo standard error of a mean is the sd divided by &radic;m (for example ${g(se10, 2)} for model B at n = 10), ` +
    `and an estimated sd has a relative error of about 1/&radic;(2m) = ${(100 / Math.sqrt(2 * cfg.m)).toFixed(1)}%. The bracketed values are asymptotic, so at n = 10 they are only approximate.`;

  const A = res.demo.A, B = res.demo.B;
  plotWithLines($("cvIndA"), A.x, A.y, A.reg, `Model A: independent, r = ${A.reg.r.toFixed(3)}`, "X ~ N(0, 1)", "Y ~ Exp(1)");
  plotWithLines($("cvIndB"), B.x, B.y, B.reg, `Model B: Y = X² + 0.5ε, r = ${B.reg.r.toFixed(3)}`, "X ~ N(0, 1)", "Y");

  plot($("cvIndSd"), {
    title: "Standard deviation of r(X, Y)", xlabel: "n (log scale)", ylabel: "sd of r", xlog: true, ylog: true,
    series: [
      { name: "A simulated", color: PAL.main, width: 2, markers: true, pts: res.rows.map((r) => [r.n, r.A.sdR]) },
      { name: "A theory 1/√n", color: PAL.main, width: 1.5, dash: true, pts: res.rows.map((r) => [r.n, 1 / Math.sqrt(r.n)]) },
      { name: "B simulated", color: PAL.orange, width: 2, markers: true, pts: res.rows.map((r) => [r.n, r.B.sdR]) },
      { name: "B theory 2.13/√n", color: PAL.orange, width: 1.5, dash: true, pts: res.rows.map((r) => [r.n, Math.sqrt(VAR_B / r.n)]) },
    ],
  });
  plot($("cvIndSq"), {
    title: "Mean of r(X², Y)", xlabel: "n (log scale)", ylabel: "mean of r(X², Y)", xlog: true, ymin: -0.1, ymax: 1,
    series: [
      { name: "A simulated", color: PAL.main, width: 2, markers: true, pts: res.rows.map((r) => [r.n, r.A.meanRq]) },
      { name: "B simulated", color: PAL.orange, width: 2, markers: true, pts: res.rows.map((r) => [r.n, r.B.meanRq]) },
      { name: "theory (0 and 0.943)", color: PAL.red, width: 1.5, dash: true, pts: [[NS[0], 0], [NS[NS.length - 1], 0]] },
      { color: PAL.red, width: 1.5, dash: true, pts: [[NS[0], R2_B], [NS[NS.length - 1], R2_B]] },
    ],
  });
}


/* ---------------------------------------------------------------------
   5. Controls
   --------------------------------------------------------------------- */

function readNumber(id) {
  const raw = String($(id).value).trim();
  return raw === "" ? NaN : Number(raw);
}
function validSeed(id) {
  const seed = readNumber(id);
  return Number.isInteger(seed) && seed >= 0 && seed <= 4294967295 ? seed : null;
}

function parseConfig() {
  const seed = validSeed("seedInput"), n = readNumber("nInput"), rho = readNumber("rhoInput");
  if (seed === null) return "The seed must be an integer between 0 and 4294967295.";
  if (!Number.isInteger(n) || n < 3 || n > 10000) return "The size n must be an integer between 3 and 10000.";
  if (!(rho >= -1 && rho <= 1)) return "The correlation ρ must be a number between −1 and 1.";
  return { seed, n, rho, key: $("presetSelect").value };
}

function parseIndConfig() {
  const seed = validSeed("indSeed"), m = readNumber("mInput");
  if (seed === null) return "The seed must be an integer between 0 and 4294967295.";
  if (!Number.isInteger(m) || m < 100 || m > 10000) return "The number of samples m must be an integer between 100 and 10000.";
  return { seed, m };
}

let running = false;
async function run() {
  if (running) return;
  const cfg = parseConfig();
  if (typeof cfg === "string") { showMsg("simError", cfg); return; }
  hideMsg("simError");
  if (cfg.key !== "custom") $("dataInput").value = toText(presetData(cfg.key, cfg));
  const data = parseData($("dataInput").value);
  if (typeof data === "string") { showMsg("simError", data); return; }
  const res = regress(data.x, data.y);
  if (!res) { showMsg("simError", "The x values or the y values are all equal: at least one regression line and the correlation are not defined."); return; }
  running = true;
  $("btnRun").disabled = true; $("btnSeed").disabled = true;
  $("simStatus").textContent = "Computing...";
  await tick();
  const t0 = performance.now();
  try {
    renderDataset(data, res, cfg.key, cfg);
    renderMulti(cfg, cfg.key, res, randomBatch(cfg.seed));
    $("simStatus").textContent = `Done in ${((performance.now() - t0) / 1000).toFixed(1)} s.`;
  } catch (err) {
    showMsg("jsError", "Error during the computation: " + err.message);
  }
  running = false;
  $("btnRun").disabled = false; $("btnSeed").disabled = false;
}

let runningInd = false;
async function runInd() {
  if (runningInd) return;
  const cfg = parseIndConfig();
  if (typeof cfg === "string") { showMsg("indError", cfg); return; }
  hideMsg("indError");
  runningInd = true;
  $("btnInd").disabled = true; $("btnIndSeed").disabled = true;
  $("indStatus").textContent = "Computing...";
  await tick();
  const t0 = performance.now();
  try {
    renderIndependence(await runIndependence(cfg), cfg);
    $("indStatus").textContent = `Done in ${((performance.now() - t0) / 1000).toFixed(1)} s.`;
  } catch (err) {
    showMsg("jsError", "Error during the computation: " + err.message);
  }
  runningInd = false;
  $("btnInd").disabled = false; $("btnIndSeed").disabled = false;
}

const randomSeed = () => String(crypto.getRandomValues(new Uint32Array(1))[0] >>> 1);

function init() {
  $("btnRun").addEventListener("click", run);
  $("btnSeed").addEventListener("click", () => { $("seedInput").value = randomSeed(); run(); });
  $("presetSelect").addEventListener("change", run);
  $("dataInput").addEventListener("input", () => { $("presetSelect").value = "custom"; });
  $("btnInd").addEventListener("click", runInd);
  $("btnIndSeed").addEventListener("click", () => { $("indSeed").value = randomSeed(); runInd(); });
  run();
  runInd();
}

document.addEventListener("DOMContentLoaded", init);
