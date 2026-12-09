"use strict";

/* =====================================================================
   HMWK 9 - The Poisson Process and the Coefficient of Determination of a Parabolic Fit.
   Exercise 1: Poisson process simulated with Bernoulli slots; empirical distributions
               of the interarrival times (Exp) and of the arrival times (Erlang).
   Exercise 2: least-squares straight line and parabola on the datasets of HMWK 8;
               R^2 of the two models, R^2 = r(y, yhat)^2, gain c^2 * sum(v^2) / SST.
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

// Sample mean and variance (divisor N - 1)
function meanVar(arr) {
  const N = arr.length;
  let mu = 0;
  for (let i = 0; i < N; i++) mu += arr[i];
  mu /= N;
  let ss = 0;
  for (let i = 0; i < N; i++) ss += (arr[i] - mu) * (arr[i] - mu);
  return { mean: mu, variance: ss / (N - 1) };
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

// Exponential and Erlang(k, lambda) distributions
const expCdf = (t, lam) => (t <= 0 ? 0 : 1 - Math.exp(-lam * t));
const expPdf = (t, lam) => (t < 0 ? 0 : lam * Math.exp(-lam * t));
function lnFact(k) { let s = 0; for (let j = 2; j <= k; j++) s += Math.log(j); return s; }
function erlangPdf(t, k, lam) {
  if (t <= 0) return k === 1 ? lam : 0;
  return Math.exp(k * Math.log(lam) + (k - 1) * Math.log(t) - lam * t - lnFact(k - 1));
}
function erlangCdf(t, k, lam) {
  if (t <= 0) return 0;
  const x = lam * t;
  let term = Math.exp(-x), sum = term;               // j = 0
  for (let j = 1; j < k; j++) { term *= x / j; sum += term; }
  return Math.max(0, 1 - sum);
}

// Kolmogorov-Smirnov distance between the sample and a continuous CDF (sorts a copy)
function ksDistance(sample, cdf) {
  const s = Float64Array.from(sample).sort(), N = s.length;
  let d = 0;
  for (let i = 0; i < N; i++) {
    const F = cdf(s[i]);
    d = Math.max(d, (i + 1) / N - F, F - i / N);
  }
  return d;
}

// Histogram drawn as a step line, normalised as a density
function histDensity(sample, lo, hi, bins) {
  const w = (hi - lo) / bins, cnt = new Float64Array(bins);
  for (const v of sample) { const b = Math.floor((v - lo) / w); if (b >= 0 && b < bins) cnt[b]++; }
  const pts = [[lo, 0]], N = sample.length;
  for (let b = 0; b < bins; b++) { const h = cnt[b] / (N * w); pts.push([lo + b * w, h], [lo + (b + 1) * w, h]); }
  pts.push([hi, 0]);
  return pts;
}

// Empirical CDF on a grid of points
function ecdfPoints(sample, lo, hi, npts) {
  const s = Float64Array.from(sample).sort(), N = s.length, pts = [];
  let i = 0;
  for (let j = 0; j <= npts; j++) {
    const t = lo + ((hi - lo) * j) / npts;
    while (i < N && s[i] <= t) i++;
    pts.push([t, i / N]);
  }
  return pts;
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
const f4 = (v) => (Number.isFinite(v) ? v.toFixed(4) : "n/a");
const f6 = (v) => (Number.isFinite(v) ? v.toFixed(6) : "n/a");
const cell = (v, t, d = 4) => `${g(v, d)} <span class="text-muted">[${g(t, d)}]</span>`;

function table(headers, rows, cls = "") {
  const head = headers.map((h) => `<th>${h}</th>`).join("");
  const body = rows.map((r) => `<tr>${r.map((c) => `<td>${c}</td>`).join("")}</tr>`).join("");
  return `<div class="table-responsive"><table class="table table-sm table-striped align-middle mb-0 ${cls}">` +
         `<thead><tr>${head}</tr></thead><tbody>${body}</tbody></table></div>`;
}


/* ---------------------------------------------------------------------
   3. Computations
   --------------------------------------------------------------------- */

/* ---- Exercise 1: Poisson process with Bernoulli slots ---- */

const P_SLOT = 0.001;          // arrival probability of one slot, p = lambda * delta
const KS_TYPICAL = 0.8687;     // mean of the Kolmogorov distribution: E[sqrt(N) * D] for large N

// Values of k shown for the arrival times
function shownK(n) {
  return [...new Set([1, 2, Math.ceil(n / 2), n])].filter((k) => k >= 1 && k <= n).sort((a, b) => a - b);
}

// m paths, each run until its n-th arrival; returns T[k-1][path] and the pooled interarrival times
async function simulatePoisson(cfg) {
  const rng = mulberry32(cfg.seed), delta = P_SLOT / cfg.lambda;
  const T = Array.from({ length: cfg.n }, () => new Float64Array(cfg.m));
  const S = new Float64Array(cfg.m * cfg.n);
  const paths = [];
  for (let j = 0; j < cfg.m; j++) {
    let slots = 0, prev = 0;
    for (let k = 0; k < cfg.n; k++) {
      do { slots++; } while (rng() >= P_SLOT);          // one Bernoulli trial per slot
      const t = slots * delta;
      T[k][j] = t;
      S[j * cfg.n + k] = t - prev;
      prev = t;
    }
    if (j < 5) paths.push(Array.from({ length: cfg.n }, (_, k) => T[k][j]));
    if (j % 200 === 199) await tick();
  }
  return { T, S, paths };
}

function analysePoisson(sim, cfg) {
  const lam = cfg.lambda, S = sim.S, N = S.length;
  const ms = meanVar(S);
  let median;
  { const s = Float64Array.from(S).sort(); median = N % 2 ? s[(N - 1) / 2] : 0.5 * (s[N / 2 - 1] + s[N / 2]); }
  let over = 0;
  for (let i = 0; i < N; i++) if (S[i] > 1 / lam) over++;
  // S_1 and S_2 of the same path (independent by theorem A)
  let r12 = null;
  if (cfg.n >= 2) {
    const a = new Float64Array(cfg.m), b = new Float64Array(cfg.m);
    for (let j = 0; j < cfg.m; j++) { a[j] = S[j * cfg.n]; b[j] = S[j * cfg.n + 1]; }
    r12 = corr(a, b);
  }
  const inter = {
    N, mean: ms.mean, variance: ms.variance, median, tail: over / N, r12,
    ks: ksDistance(S, (t) => expCdf(t, lam)),
  };
  const arr = shownK(cfg.n).map((k) => {
    const v = meanVar(sim.T[k - 1]);
    return { k, mean: v.mean, variance: v.variance, ks: ksDistance(sim.T[k - 1], (t) => erlangCdf(t, k, lam)) };
  });
  return { inter, arr };
}

/* ---- Exercise 2: datasets (as in HMWK 8) ---- */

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
  if (x.length < 4) return "The dataset needs at least 4 pairs (x, y).";
  return { x, y };
}

/* ---- Exercise 2: straight line and parabola ---- */

// Solves the 3 x 3 system A z = r by Gaussian elimination with partial pivoting
function solve3(A, r) {
  const M = A.map((row, i) => [...row, r[i]]);
  for (let c = 0; c < 3; c++) {
    let p = c;
    for (let i = c + 1; i < 3; i++) if (Math.abs(M[i][c]) > Math.abs(M[p][c])) p = i;
    [M[c], M[p]] = [M[p], M[c]];
    for (let i = c + 1; i < 3; i++) {
      const f = M[i][c] / M[c][c];
      for (let j = c; j < 4; j++) M[i][j] -= f * M[c][j];
    }
  }
  const z = [0, 0, 0];
  for (let i = 2; i >= 0; i--) {
    let s = M[i][3];
    for (let j = i + 1; j < 3; j++) s -= M[i][j] * z[j];
    z[i] = s / M[i][i];
  }
  return z;
}

// Least-squares line and parabola; returns null if fewer than 3 distinct x values or y constant
function fitBoth(x, y) {
  const n = x.length;
  if (new Set(x).size < 3) return null;
  let mx = 0, my = 0;
  for (let i = 0; i < n; i++) { mx += x[i]; my += y[i]; }
  mx /= n; my /= n;
  let Sxx = 0, Syy = 0, Sxy = 0;
  for (let i = 0; i < n; i++) { const u = x[i] - mx, v = y[i] - my; Sxx += u * u; Syy += v * v; Sxy += u * v; }
  if (!(Syy > 0)) return null;
  const sx = Math.sqrt(Sxx / (n - 1));

  // straight line y = a1 + b1 x
  const b1 = Sxy / Sxx, a1 = my - b1 * mx, r = Sxy / Math.sqrt(Sxx * Syy);

  // parabola in the scaled variable u = (x - mean x) / s_x: y = al + be u + ga u^2
  const u = x.map((v) => (v - mx) / sx);
  let s1 = 0, s2 = 0, s3 = 0, s4 = 0, t0 = 0, t1 = 0, t2 = 0;
  for (let i = 0; i < n; i++) {
    const ui = u[i], u2 = ui * ui;
    s1 += ui; s2 += u2; s3 += u2 * ui; s4 += u2 * u2;
    t0 += y[i]; t1 += ui * y[i]; t2 += u2 * y[i];
  }
  const [al, be, ga] = solve3([[n, s1, s2], [s1, s2, s3], [s2, s3, s4]], [t0, t1, t2]);
  // back to the original variable x
  const c = ga / (sx * sx), b = be / sx - 2 * ga * mx / (sx * sx), a = al - be * mx / sx + ga * mx * mx / (sx * sx);

  // residuals, sums of squares, residuals v of x^2 on (1, x) in the scaled variable (v_x = s_x^2 * v_u)
  let mu2 = 0;
  for (let i = 0; i < n; i++) mu2 += u[i] * u[i];
  mu2 /= n;
  let Suu = 0, Suw = 0;
  for (let i = 0; i < n; i++) { Suu += u[i] * u[i]; Suw += u[i] * (u[i] * u[i] - mu2); }  // mean of u is 0
  const bw = Suw / Suu;
  let SSEl = 0, SSRl = 0, SSEp = 0, SSRp = 0, sumV2 = 0, sumEX2 = 0;
  const fitL = new Float64Array(n), fitP = new Float64Array(n), resL = new Float64Array(n), resP = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    fitL[i] = a1 + b1 * x[i];
    fitP[i] = al + be * u[i] + ga * u[i] * u[i];
    resL[i] = y[i] - fitL[i]; resP[i] = y[i] - fitP[i];
    SSEl += resL[i] * resL[i]; SSRl += (fitL[i] - my) * (fitL[i] - my);
    SSEp += resP[i] * resP[i]; SSRp += (fitP[i] - my) * (fitP[i] - my);
    const vu = u[i] * u[i] - mu2 - bw * u[i];
    sumV2 += vu * vu;
    sumEX2 += resL[i] * u[i] * u[i];       // proportional to sum e_i x_i^2 (the e_i are orthogonal to 1 and x)
  }
  const SST = Syy;
  const adj = (R2, p) => (n - p - 1 > 0 ? 1 - (1 - R2) * (n - 1) / (n - p - 1) : NaN);
  const R2l = 1 - SSEl / SST, R2p = 1 - SSEp / SST;
  return {
    n, mx, my, r, a1, b1, a, b, c, SST,
    line: { SSE: SSEl, SSR: SSRl, R2: R2l, adj: adj(R2l, 1) },
    par: { SSE: SSEp, SSR: SSRp, R2: R2p, adj: adj(R2p, 2) },
    rYhat2: corr(y, fitP) ** 2,
    gain: (ga * ga * sumV2) / SST,           // c^2 * sum v_i^2 / SST, written in the scaled variable
    cResid: sumEX2 / sumV2 / (sx * sx),      // sum e_i v_i / sum v_i^2, converted from u to x: equals c
    ga, resL, resP,
  };
}


/* ---------------------------------------------------------------------
   4. Rendering
   --------------------------------------------------------------------- */

/* ---- Exercise 1 ---- */

function renderPoisson(sim, res, cfg) {
  const lam = cfg.lambda, I = res.inter;
  const typS = KS_TYPICAL / Math.sqrt(I.N), typT = KS_TYPICAL / Math.sqrt(cfg.m);
  const rows = [
    ["Number of values N", fmtInt(I.N), "&ndash;"],
    ["Mean", g(I.mean), `1/&lambda; = ${g(1 / lam)}`],
    ["Variance", g(I.variance), `1/&lambda;&sup2; = ${g(1 / (lam * lam))}`],
    ["Median", g(I.median), `(ln 2)/&lambda; = ${g(Math.LN2 / lam)}`],
    ["Fraction above the mean 1/&lambda;", g(I.tail), `e<sup>&minus;1</sup> = ${g(Math.exp(-1))}`],
    ["Correlation of S<sub>1</sub> and S<sub>2</sub> (same path)", I.r12 === null ? "n/a (n = 1)" : g(I.r12, 3), "0 (independence)"],
    ["KS distance D to Exp(&lambda;)", g(I.ks, 3), `typical size &asymp; ${g(typS, 2)}`],
  ];
  $("interTable").innerHTML = table(["Quantity", "Empirical", "Theoretical"], rows, "compact");
  $("interNote").innerHTML =
    `Monte Carlo error: the standard error of the mean is about (1/&lambda;)/&radic;N = ${g(1 / lam / Math.sqrt(I.N), 2)}, ` +
    `that of a correlation over m paths about 1/&radic;m = ${g(1 / Math.sqrt(cfg.m), 2)}.`;

  $("arrTable").innerHTML = table(
    ["k", "Mean of T<sub>k</sub> [k/&lambda;]", "Variance of T<sub>k</sub> [k/&lambda;&sup2;]", "KS distance to Erlang(k, &lambda;)", "Typical KS size 0.87/&radic;m"],
    res.arr.map((a) => [a.k, cell(a.mean, a.k / lam), cell(a.variance, a.k / (lam * lam)), g(a.ks, 3), g(typT, 2)]), "compact");
  $("arrNote").innerHTML =
    `Each row uses m = ${fmtInt(cfg.m)} values. The standard error of the mean of T<sub>k</sub> is &radic;k/(&lambda;&radic;m), ` +
    `for example ${g(Math.sqrt(cfg.n) / (lam * Math.sqrt(cfg.m)), 2)} for k = ${cfg.n}; an estimated variance has a relative error of a few percent.`;

  // sample paths of N(t)
  const tEnd = Math.max(...sim.paths.map((p) => p[p.length - 1]));
  const series = sim.paths.map((p, j) => {
    const pts = [[0, 0]];
    p.forEach((t, k) => { pts.push([t, k], [t, k + 1]); });
    pts.push([tEnd * 1.02, p.length]);
    return { name: j === 0 ? "five paths" : undefined, color: fnColor(j), width: 1.5, pts };
  });
  series.push({ name: "\u03bbt", color: PAL.red, dash: true, width: 1.5, pts: [[0, 0], [tEnd * 1.02, lam * tEnd * 1.02]] });
  plot($("cvPaths"), { title: "Sample paths of N(t)", xlabel: "t", ylabel: "N(t)", xmin: 0, xmax: tEnd * 1.02, ymin: 0, ymax: cfg.n + 0.5, series });

  // interarrival histogram
  const hiS = 5 / lam, grid = Array.from({ length: 201 }, (_, i) => (hiS * i) / 200);
  plot($("cvInter"), {
    title: `Interarrival times (N = ${fmtInt(I.N)})`, xlabel: "s", ylabel: "density", xmin: 0, xmax: hiS, ymin: 0,
    series: [
      { name: "histogram", color: PAL.main, width: 1.5, pts: histDensity(sim.S, 0, hiS, 50) },
      { name: "\u03bb e^(\u2212\u03bbs)", color: PAL.red, dash: true, width: 2, pts: grid.map((t) => [t, expPdf(t, lam)]) },
    ],
  });

  // arrival times: densities and CDFs
  const ks = res.arr.map((a) => a.k), kMax = ks[ks.length - 1];
  const hiT = (kMax + 4 * Math.sqrt(kMax)) / lam, gridT = Array.from({ length: 301 }, (_, i) => (hiT * i) / 300);
  const pdfSeries = [], cdfSeries = [];
  ks.forEach((k, j) => {
    const col = fnColor(j);
    pdfSeries.push({ name: `k = ${k}`, color: col, width: 1.5, pts: histDensity(sim.T[k - 1], 0, hiT, 60) });
    pdfSeries.push({ color: col, dash: true, width: 1.5, pts: gridT.map((t) => [t, erlangPdf(t, k, lam)]) });
    cdfSeries.push({ name: `k = ${k}`, color: col, width: 1.5, pts: ecdfPoints(sim.T[k - 1], 0, hiT, 300) });
    cdfSeries.push({ color: col, dash: true, width: 1.5, pts: gridT.map((t) => [t, erlangCdf(t, k, lam)]) });
  });
  pdfSeries.push({ name: "Erlang (dashed)", color: PAL.main, dash: true, width: 1.5, pts: [] });
  cdfSeries.push({ name: "Erlang (dashed)", color: PAL.main, dash: true, width: 1.5, pts: [] });
  const yTop = Math.min(lam * 1.05, Math.max(...ks.map((k) => erlangPdf(Math.max((k - 1) / lam, 1e-9), k, lam))) * 1.25);
  plot($("cvArrPdf"), { title: "Arrival times: densities", xlabel: "t", ylabel: "density", xmin: 0, xmax: hiT, ymin: 0, ymax: yTop, series: pdfSeries });
  plot($("cvArrCdf"), { title: "Arrival times: distribution functions", xlabel: "t", ylabel: "P(T\u2096 \u2264 t)", xmin: 0, xmax: hiT, ymin: 0, ymax: 1.02, series: cdfSeries });

  // values quoted in the Discussion
  $("dMeanS").textContent = g(I.mean);
  $("dMeanSth").textContent = g(1 / lam);
  $("dKsS").textContent = "D = " + g(I.ks, 3);
  $("dKsSth").textContent = "about " + g(typS, 2);
}

/* ---- Exercise 2 ---- */

const signed = (v) => `${v < 0 ? "&minus;" : "+"} ${g(Math.abs(v))}`;
const lineEq = (f) => `y = ${g(f.a1)} ${signed(f.b1)}&middot;x`;
const parEq = (f) => `y = ${g(f.a)} ${signed(f.b)}&middot;x ${signed(f.c)}&middot;x&sup2;`;

function renderFit(data, f) {
  $("fitTable").innerHTML = table(["Model", "Fitted equation", "SSE", "SSR", "R&sup2;", "Adjusted R&sup2;"], [
    ["Straight line (p = 1)", lineEq(f), g(f.line.SSE), g(f.line.SSR), f4(f.line.R2), f4(f.line.adj)],
    ["Parabola (p = 2)", parEq(f), g(f.par.SSE), g(f.par.SSR), f4(f.par.R2), f4(f.par.adj)],
  ], "compact");

  const r2 = f.r * f.r;
  $("checkTable").innerHTML = table(["Quantity", "Computed", "Should equal", "Absolute difference"], [
    ["Line: R&sup2; = 1 &minus; SSE/SST", f6(f.line.R2), `r(x, y)&sup2; = ${f6(r2)}`, ge(Math.abs(f.line.R2 - r2))],
    ["Parabola: SSR + SSE", g(f.par.SSR + f.par.SSE, 8), `SST = ${g(f.SST, 8)}`, ge(Math.abs(f.par.SSR + f.par.SSE - f.SST))],
    ["Parabola: R&sup2;", f6(f.par.R2), `r(y, &ycirc;)&sup2; = ${f6(f.rYhat2)}`, ge(Math.abs(f.par.R2 - f.rYhat2))],
    ["Coefficient of x&sup2; from the line residuals, &sum;e<sub>i</sub>v<sub>i</sub>/&sum;v<sub>i</sub>&sup2;", g(f.cResid, 6), `c = ${g(f.c, 6)}`, ge(Math.abs(f.cResid - f.c))],
    ["Gain R&sup2;<sub>par</sub> &minus; R&sup2;<sub>line</sub>", f6(f.par.R2 - f.line.R2), `c&sup2;&sum;v<sub>i</sub>&sup2;/SST = ${f6(f.gain)}`, ge(Math.abs(f.par.R2 - f.line.R2 - f.gain))],
    ["Parabola: R&sup2; against r(x, y)&sup2; (not an identity)", f6(f.par.R2), `r(x, y)&sup2; = ${f6(r2)}`, ge(Math.abs(f.par.R2 - r2))],
  ], "compact");

  // data, line and parabola
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (let i = 0; i < data.x.length; i++) { x0 = Math.min(x0, data.x[i]); x1 = Math.max(x1, data.x[i]); y0 = Math.min(y0, data.y[i]); y1 = Math.max(y1, data.y[i]); }
  const px = (x1 - x0) * 0.06, py = (y1 - y0) * 0.12;
  x0 -= px; x1 += px; y0 -= py; y1 += py;
  const grid = Array.from({ length: 201 }, (_, i) => x0 + ((x1 - x0) * i) / 200);
  const size = data.x.length > 200 ? 2 : 3;
  plot($("cvFit"), {
    title: "Data, straight line and parabola", xlabel: "x", ylabel: "y", xmin: x0, xmax: x1, ymin: y0, ymax: y1,
    series: [
      { name: "data", color: PAL.blue, line: false, markers: true, size, alpha: 0.85, pts: data.x.map((v, i) => [v, data.y[i]]) },
      { name: `line, R\u00b2 = ${f.line.R2.toFixed(3)}`, color: PAL.red, width: 2, pts: [[x0, f.a1 + f.b1 * x0], [x1, f.a1 + f.b1 * x1]] },
      { name: `parabola, R\u00b2 = ${f.par.R2.toFixed(3)}`, color: PAL.green, width: 2, pts: grid.map((t) => [t, f.a + f.b * t + f.c * t * t]) },
    ],
  });

  // residuals against x
  plot($("cvRes"), {
    title: "Residuals against x", xlabel: "x", ylabel: "residual", xmin: x0, xmax: x1,
    series: [
      { name: "line", color: PAL.red, line: false, markers: true, size, alpha: 0.8, pts: data.x.map((v, i) => [v, f.resL[i]]) },
      { name: "parabola", color: PAL.green, line: false, markers: true, size, alpha: 0.8, pts: data.x.map((v, i) => [v, f.resP[i]]) },
      { name: "zero", color: PAL.main, dash: true, width: 1, pts: [[x0, 0], [x1, 0]] },
    ],
  });

  $("dR2lin").textContent = f.line.R2.toFixed(4);
  $("dR2par").textContent = f.par.R2.toFixed(4);
}

function renderMulti(cfg, currentKey, currentData) {
  const rows = [];
  const add = (name, d) => {
    const f = fitBoth(d.x, d.y);
    if (!f) {
      const r = corr(d.x, d.y);
      rows.push([name, fmtInt(d.x.length), f4(r * r), "not defined (fewer than 3 distinct x)", "&ndash;", "&ndash;", "&ndash;", "&ndash;"]);
      return;
    }
    rows.push([name, fmtInt(f.n), f4(f.r * f.r), f4(f.par.R2), g(f.c, 3), f4(f.par.R2 - f.r * f.r), f4(f.line.adj), f4(f.par.adj)]);
  };
  for (const key of ["normal", "quad", "ans1", "ans2", "ans3", "ans4"]) add(PRESET_NAMES[key] + (key === currentKey ? " (current)" : ""), presetData(key, cfg));
  if (currentKey === "custom") add("Custom (current)", currentData);
  $("multiTable").innerHTML = table(
    ["Dataset", "n", "r&sup2; = R&sup2;<sub>line</sub>", "R&sup2;<sub>par</sub>", "c", "R&sup2;<sub>par</sub> &minus; r&sup2;", "Adjusted R&sup2; line", "Adjusted R&sup2; parabola"], rows, "compact");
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
  const seed = validSeed("seedInput"), lambda = readNumber("lambdaInput"), n = readNumber("nArrInput"), m = readNumber("mInput");
  if (seed === null) return "The seed must be an integer between 0 and 4294967295.";
  if (!(lambda > 0 && lambda <= 100)) return "The rate λ must be a number greater than 0 and at most 100.";
  if (!Number.isInteger(n) || n < 1 || n > 50) return "The number of arrivals per path n must be an integer between 1 and 50.";
  if (!Number.isInteger(m) || m < 100 || m > 20000) return "The number of paths m must be an integer between 100 and 20000.";
  if (m * n > 200000) return "The product m·n must be at most 200,000.";
  return { seed, lambda, n, m };
}

function parseRegConfig() {
  const seed = validSeed("regSeed"), n = readNumber("nInput"), rho = readNumber("rhoInput");
  if (seed === null) return "The seed must be an integer between 0 and 4294967295.";
  if (!Number.isInteger(n) || n < 4 || n > 10000) return "The size n must be an integer between 4 and 10000.";
  if (!(rho >= -1 && rho <= 1)) return "The correlation ρ must be a number between −1 and 1.";
  return { seed, n, rho, key: $("presetSelect").value };
}

let running = false;
async function run() {
  if (running) return;
  const cfg = parseConfig();
  if (typeof cfg === "string") { showMsg("simError", cfg); return; }
  hideMsg("simError");
  running = true;
  $("btnRun").disabled = true; $("btnSeed").disabled = true;
  $("simStatus").textContent = "Computing...";
  await tick();
  const t0 = performance.now();
  try {
    const sim = await simulatePoisson(cfg);
    renderPoisson(sim, analysePoisson(sim, cfg), cfg);
    $("simStatus").textContent = `Done in ${((performance.now() - t0) / 1000).toFixed(1)} s.`;
  } catch (err) {
    showMsg("jsError", "Error during the computation: " + err.message);
  }
  running = false;
  $("btnRun").disabled = false; $("btnSeed").disabled = false;
}

let runningReg = false;
async function runReg() {
  if (runningReg) return;
  const cfg = parseRegConfig();
  if (typeof cfg === "string") { showMsg("regError", cfg); return; }
  hideMsg("regError");
  if (cfg.key !== "custom") $("dataInput").value = toText(presetData(cfg.key, cfg));
  const data = parseData($("dataInput").value);
  if (typeof data === "string") { showMsg("regError", data); return; }
  const f = fitBoth(data.x, data.y);
  if (!f) {
    // clear the results of the previous dataset, but keep the comparison table of Section 2.4
    showMsg("regError", "The parabola needs at least three distinct x values and y values that are not all equal (Anscombe IV has only two distinct x values).");
    for (const id of ["fitTable", "checkTable"]) $(id).innerHTML = "";
    for (const id of ["cvFit", "cvRes"]) { const cv = $(id); cv.getContext("2d").clearRect(0, 0, cv.width, cv.height); }
    $("dR2lin").textContent = "n/a"; $("dR2par").textContent = "n/a";
    renderMulti(cfg, cfg.key, data);
    return;
  }
  runningReg = true;
  $("btnReg").disabled = true; $("btnRegSeed").disabled = true;
  $("regStatus").textContent = "Computing...";
  await tick();
  const t0 = performance.now();
  try {
    renderFit(data, f);
    renderMulti(cfg, cfg.key, data);
    $("regStatus").textContent = `Done in ${((performance.now() - t0) / 1000).toFixed(1)} s.`;
  } catch (err) {
    showMsg("jsError", "Error during the computation: " + err.message);
  }
  runningReg = false;
  $("btnReg").disabled = false; $("btnRegSeed").disabled = false;
}

const randomSeed = () => String(crypto.getRandomValues(new Uint32Array(1))[0] >>> 1);

function init() {
  $("btnRun").addEventListener("click", run);
  $("btnSeed").addEventListener("click", () => { $("seedInput").value = randomSeed(); run(); });
  $("btnReg").addEventListener("click", runReg);
  $("btnRegSeed").addEventListener("click", () => { $("regSeed").value = randomSeed(); runReg(); });
  $("presetSelect").addEventListener("change", runReg);
  $("dataInput").addEventListener("input", () => { $("presetSelect").value = "custom"; });
  run();
  runReg();
}

document.addEventListener("DOMContentLoaded", init);
