"use strict";

/* =====================================================================
   HMWK 10 - Geometric Brownian Motion and Ornstein-Uhlenbeck Paths,
             the Poisson Limit of the Multinomial and the Markov and Chebyshev Inequalities.
   Exercise 1: the slot simulation of HMWK 9 with Brownian increments in place of Bernoulli arrivals;
               geometric Brownian motion and Ornstein-Uhlenbeck process driven by the same noise.
   Exercise 2: multinomial with rare categories p_i = lambda_i / n against independent Poisson laws:
               exact total variation distance, coupling bound, correlations.
   Exercise 3: Markov and Chebyshev bounds against exact tail probabilities.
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

// Complementary error function (Chebyshev fit, relative error below 1.2e-7)
function erfc(x) {
  const z = Math.abs(x), t = 1 / (1 + 0.5 * z);
  const r = t * Math.exp(-z * z - 1.26551223 + t * (1.00002368 + t * (0.37409196 + t * (0.09678418 +
            t * (-0.18628806 + t * (0.27886807 + t * (-1.13520398 + t * (1.48851587 +
            t * (-0.82215223 + t * 0.17087277)))))))));
  return x >= 0 ? r : 2 - r;
}
const normCdf = (x) => 0.5 * erfc(-x / Math.SQRT2);
const normPdf = (x) => Math.exp(-0.5 * x * x) / Math.sqrt(2 * Math.PI);

// Inverse of the standard normal distribution function (Acklam's rational approximation)
function normInv(p) {
  const a = [-3.969683028665376e+01, 2.209460984245205e+02, -2.759285104469687e+02, 1.383577518672690e+02, -3.066479806614716e+01, 2.506628277459239e+00];
  const b = [-5.447609879822406e+01, 1.615858368580409e+02, -1.556989798598866e+02, 6.680131188771972e+01, -1.328068155288572e+01];
  const c = [-7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e+00, -2.549732539343734e+00, 4.374664141464968e+00, 2.938163982698783e+00];
  const d = [7.784695709041462e-03, 3.224671290700398e-01, 2.445134137142996e+00, 3.754408661907416e+00];
  const lo = 0.02425;
  if (p < lo) {
    const q = Math.sqrt(-2 * Math.log(p));
    return (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1);
  }
  if (p > 1 - lo) return -normInv(1 - p);
  const q = p - 0.5, r = q * q;
  return (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q /
         (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1);
}

// Sample mean, variance (divisor N - 1) and standard errors of both
function moments(arr) {
  const N = arr.length;
  let mu = 0;
  for (let i = 0; i < N; i++) mu += arr[i];
  mu /= N;
  let s2 = 0, s4 = 0;
  for (let i = 0; i < N; i++) { const d = (arr[i] - mu) * (arr[i] - mu); s2 += d; s4 += d * d; }
  const variance = s2 / (N - 1), m2 = s2 / N, m4 = s4 / N;
  return { mean: mu, variance, seMean: Math.sqrt(variance / N), seVar: Math.sqrt(Math.max(m4 - m2 * m2, 0) / N) };
}

// Empirical quantile of a sorted array (linear interpolation)
function quantileSorted(s, q) {
  const h = (s.length - 1) * q, i = Math.floor(h);
  return i + 1 < s.length ? s[i] + (h - i) * (s[i + 1] - s[i]) : s[i];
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

// ln k! for k = 0 .. 999 (the computations of Exercise 2 never need larger arguments)
const LF = (() => { const t = new Float64Array(1000); for (let k = 2; k < 1000; k++) t[k] = t[k - 1] + Math.log(k); return t; })();


/* ---------------------------------------------------------------------
   2. Generic chart: lines, markers, vertical lines, log axes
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
  for (const s of o.series) if (s.pts) for (const p of s.pts) touch(p[0], p[1]);
  if (o.xmin !== undefined) x0 = o.xmin;
  if (o.xmax !== undefined) x1 = o.xmax;
  if (o.ymin !== undefined) y0 = o.ymin;
  if (o.ymax !== undefined) y1 = o.ymax;
  if (!(x1 > x0)) { if (o.xlog) { x0 /= 2; x1 *= 2; } else { x0 -= 1; x1 += 1; } }
  if (!(y1 > y0)) { if (o.ylog) { y0 /= 2; y1 *= 2; } else { y0 -= 1; y1 += 1; } }
  if (o.ymin === undefined) { if (o.ylog) y0 /= 1.5; else y0 -= (y1 - y0) * 0.06; }
  if (o.ymax === undefined) { if (o.ylog) y1 *= 1.5; else y1 += (y1 - y0) * 0.06; }

  // legend layout
  const L = 68, R = 38, T = 34;
  ctx.font = "11px sans-serif";
  const items = o.series.filter((s) => s.name);
  const rows = [[]];
  let rowW = 0;
  for (const s of items) {
    const w = 26 + ctx.measureText(s.name).width + 14;
    if (rowW + w > W - L - 8 && rows[rows.length - 1].length) { rows.push([]); rowW = 0; }
    rows[rows.length - 1].push([s, w]); rowW += w;
  }
  const B = 46 + rows.length * 17;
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
      if (s.line !== false) { ctx.beginPath(); ctx.moveTo(lx, ly - 4); ctx.lineTo(lx + 18, ly - 4); ctx.stroke(); }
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
const ge = (v) => (v === null || !Number.isFinite(v) ? "n/a" : v === 0 ? "0" : v.toExponential(2)); // small quantities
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

/* ---- Exercise 1: geometric Brownian motion and Ornstein-Uhlenbeck process ---- */

const N_SHOWN = 20;      // paths drawn in the charts
const N_CHECK = 40;      // checkpoints in [0, T] where all paths are recorded
const KS_TYPICAL = 0.8687;

// Theoretical moments and quantiles
const gbm = {
  mean: (c, t) => c.S0 * Math.exp(c.mu * t),
  variance: (c, t) => c.S0 * c.S0 * Math.exp(2 * c.mu * t) * Math.expm1(c.sigS * c.sigS * t),
  quantile: (c, t, q) => c.S0 * Math.exp((c.mu - 0.5 * c.sigS * c.sigS) * t + c.sigS * Math.sqrt(t) * normInv(q)),
  logMean: (c, t) => Math.log(c.S0) + (c.mu - 0.5 * c.sigS * c.sigS) * t,
};
const ou = {
  mean: (c, t) => c.xbar + (c.X0 - c.xbar) * Math.exp(-c.theta * t),
  variance: (c, t) => (c.sigX * c.sigX * -Math.expm1(-2 * c.theta * t)) / (2 * c.theta),
  quantile: (c, t, q) => ou.mean(c, t) + Math.sqrt(ou.variance(c, t)) * normInv(q),
};

// m paths on the grid t_k = k * delta, delta = T / n; both processes use the same increment of each slot
async function simulateDiffusions(cfg) {
  const rng = mulberry32(cfg.seed), z = normalGen(rng);
  const n = cfg.steps, dt = cfg.T / n, sq = Math.sqrt(dt);
  const K = Math.min(N_CHECK, n);
  const idx = Array.from({ length: K + 1 }, (_, j) => Math.round((j * n) / K));
  const snapS = idx.map(() => new Float64Array(cfg.m)), snapX = idx.map(() => new Float64Array(cfg.m));
  const stride = Math.max(1, Math.floor(n / 400)), pathsS = [], pathsX = [];
  const gbmDrift = (cfg.mu - 0.5 * cfg.sigS * cfg.sigS) * dt;              // exact scheme
  const eT = Math.exp(-cfg.theta * dt), ouSd = cfg.sigX * Math.sqrt(-Math.expm1(-2 * cfg.theta * dt) / (2 * cfg.theta));
  const gauss = cfg.incr === "gauss", euler = cfg.scheme === "euler";
  for (let j = 0; j < cfg.m; j++) {
    let S = cfg.S0, X = cfg.X0, next = 1;
    snapS[0][j] = S; snapX[0][j] = X;
    const keep = j < N_SHOWN, ps = keep ? [[0, S]] : null, px = keep ? [[0, X]] : null;
    for (let k = 1; k <= n; k++) {
      const e = gauss ? z() : (rng() < 0.5 ? -1 : 1);       // one increment per slot: N(0,1) or +-1
      const dW = sq * e;
      if (euler) {
        S += cfg.mu * S * dt + cfg.sigS * S * dW;
        X += cfg.theta * (cfg.xbar - X) * dt + cfg.sigX * dW;
      } else {
        S *= Math.exp(gbmDrift + cfg.sigS * dW);
        X = cfg.xbar + (X - cfg.xbar) * eT + ouSd * e;
      }
      if (k === idx[next]) { snapS[next][j] = S; snapX[next][j] = X; next++; }
      if (keep && (k % stride === 0 || k === n)) { ps.push([k * dt, S]); px.push([k * dt, X]); }
    }
    if (keep) { pathsS.push(ps); pathsX.push(px); }
    if (j % 100 === 99) await tick();
  }
  return { times: idx.map((i) => i * dt), snapS, snapX, pathsS, pathsX, dt };
}

function analyseDiffusions(sim, cfg) {
  const K = sim.times.length - 1;
  const curve = (snap) => snap.map((arr, j) => {
    const mo = moments(arr), s = Float64Array.from(arr).sort();
    return { t: sim.times[j], ...mo, q05: quantileSorted(s, 0.05), q50: quantileSorted(s, 0.5), q95: quantileSorted(s, 0.95), min: s[0] };
  });
  const cS = curve(sim.snapS), cX = curve(sim.snapX);
  const ST = sim.snapS[K], XT = sim.snapX[K], T = sim.times[K];
  const muL = gbm.logMean(cfg, T), sdL = cfg.sigS * Math.sqrt(T);
  const ksS = ksDistance(ST, (s) => (s <= 0 ? 0 : normCdf((Math.log(s) - muL) / sdL)));
  const mX = ou.mean(cfg, T), sdX = Math.sqrt(ou.variance(cfg, T));
  const ksX = ksDistance(XT, (x) => normCdf((x - mX) / sdX));
  let negS = 0, negX = 0;
  for (let j = 0; j < cfg.m; j++) { if (ST[j] <= 0) negS++; if (XT[j] < 0) negX++; }
  // correlation between S_T and X_T over the paths (same noise)
  let a = 0, b = 0;
  for (let j = 0; j < cfg.m; j++) { a += ST[j]; b += XT[j]; }
  a /= cfg.m; b /= cfg.m;
  let sab = 0, saa = 0, sbb = 0;
  for (let j = 0; j < cfg.m; j++) { const u = ST[j] - a, v = XT[j] - b; sab += u * v; saa += u * u; sbb += v * v; }
  return { cS, cX, T, ksS, ksX, negS, negX, rST: sab / Math.sqrt(saa * sbb) };
}

/* ---- Exercise 2: multinomial with rare categories against independent Poisson laws ---- */

const N_LIST = [5, 10, 20, 50, 100, 200, 500, 1000, 10000, 100000];

// Exact total variation distances for every n of N_LIST with n > Lambda
function poissonLimit(lams) {
  const k = lams.length, Lam = lams.reduce((s, v) => s + v, 0);
  const Kc = [0, 1, 2].map((i) => (i < k ? Math.ceil(lams[i] + 10 * Math.sqrt(lams[i]) + 10) : 0));
  const lamAll = [0, 1, 2].map((i) => (i < k ? lams[i] : 1));
  const poisLog = (x, lam) => -lam + x * Math.log(lam) - LF[x];
  // Poisson log-probabilities on the grid (independent of n)
  const PL = [0, 1, 2].map((i) => Array.from({ length: Kc[i] + 1 }, (_, x) => (i < k ? poisLog(x, lamAll[i]) : 0)));
  const sMax = Kc[0] + Kc[1] + Kc[2];
  const rows = [];
  for (const n of N_LIST.filter((v) => v > Lam)) {
    const logp = lamAll.map((l) => Math.log(l / n)), logp0 = Math.log1p(-Lam / n);
    // ln of n (n - 1) ... (n - s + 1), the falling factorial, for s <= min(sMax, n)
    const ff = new Float64Array(sMax + 1);
    for (let s = 1; s <= sMax; s++) ff[s] = s <= n ? ff[s - 1] + Math.log(n - s + 1) : -Infinity;
    let sumAbs = 0, massM = 0, massP = 0;
    for (let x1 = 0; x1 <= Kc[0]; x1++) for (let x2 = 0; x2 <= Kc[1]; x2++) for (let x3 = 0; x3 <= Kc[2]; x3++) {
      const s = x1 + x2 + x3;
      const lp = PL[0][x1] + PL[1][x2] + PL[2][x3];
      const pP = Math.exp(lp);
      let pM = 0;
      if (s <= n) {
        let lm = ff[s] - LF[x1] - LF[x2] - LF[x3] + (n - s) * logp0;
        lm += x1 * logp[0] + (k > 1 ? x2 * logp[1] : 0) + (k > 2 ? x3 * logp[2] : 0);
        pM = Math.exp(lm);
      }
      sumAbs += Math.abs(pM - pP); massM += pM; massP += pP;
    }
    const tv = 0.5 * (sumAbs + Math.max(0, 1 - massM) + Math.max(0, 1 - massP));
    // marginal X_1 ~ Binomial(n, lambda_1 / n) against Poisson(lambda_1)
    const lq = Math.log1p(-lams[0] / n);
    let sumM = 0, mM = 0, mP = 0;
    const pmfB = [];
    for (let x = 0; x <= Kc[0]; x++) {
      const pb = x <= n ? Math.exp(ff[x] - LF[x] + x * logp[0] + (n - x) * lq) : 0;
      const pp = Math.exp(PL[0][x]);
      pmfB.push(pb);
      sumM += Math.abs(pb - pp); mM += pb; mP += pp;
    }
    const tvMarg = 0.5 * (sumM + Math.max(0, 1 - mM) + Math.max(0, 1 - mP));
    const P = Lam / n, p1 = lams[0] / n, p2 = k > 1 ? lams[1] / n : 0;
    rows.push({
      n, tv, tvMarg, bound: n * P * -Math.expm1(-P), pmfB,
      corr12: k > 1 ? -Math.sqrt((p1 * p2) / ((1 - p1) * (1 - p2))) : null,
      pZero: Math.exp(n * logp0),
    });
  }
  return { k, Lam, rows, K1: Kc[0], pmfP: PL[0].map(Math.exp) };
}

/* ---- Exercise 3: exact tail probabilities ---- */

// Markov: P(X >= a) for distributions with E[X] = 1
function poissonTail(a, lam) {             // P(X >= a), X ~ Poisson(lam)
  const k0 = Math.ceil(a - 1e-12);
  if (k0 <= 0) return 1;
  let term = Math.exp(-lam), cdf = term;
  for (let j = 1; j < k0; j++) { term *= lam / j; cdf += term; }
  return Math.max(0, 1 - cdf);
}
const TAIL_COLORS = [PAL.main, PAL.orange, PAL.green, PAL.blue];
const MARKOV = [
  { name: "Exponential(1)", short: "Exp(1)", tail: (a) => Math.exp(-a) },
  { name: "Uniform(0, 2)", short: "U(0, 2)", tail: (a) => Math.max(0, 1 - a / 2) },
  { name: "Poisson(1)", short: "Poisson(1)", tail: (a) => poissonTail(a, 1) },
  { name: "Two-point {0, 4}, P(4) = 1/4", short: "two-point", tail: (a) => (a <= 4 ? 0.25 : 0) },
];
// Chebyshev: P(|X - mu| >= k sigma)
const CHEB = [
  { name: "Normal N(0, 1)", short: "N(0, 1)", tail: (k) => erfc(k / Math.SQRT2) },
  { name: "Exponential(1)", short: "Exp(1)", tail: (k) => Math.exp(-(1 + k)) + (k < 1 ? -Math.expm1(-(1 - k)) : 0) },
  { name: "Uniform(0, 1)", short: "U(0, 1)", tail: (k) => Math.max(0, 1 - (2 * k) / Math.sqrt(12)) },
  { name: "Three-point {&minus;2, 0, 2}, P(&plusmn;2) = 1/8", short: "three-point", tail: (k) => (k <= 2 ? 0.25 : 0) },
];


/* ---------------------------------------------------------------------
   4. Rendering
   --------------------------------------------------------------------- */

/* ---- Exercise 1 ---- */

function renderDiffusions(sim, res, cfg) {
  const K = sim.times.length - 1, T = res.T;
  const pick = [Math.round(K / 4), Math.round(K / 2), Math.round((3 * K) / 4), K].filter((v, i, a) => v > 0 && a.indexOf(v) === i);
  $("momTable").innerHTML = table(
    ["t", "GBM mean [S<sub>0</sub>e<sup>&mu;t</sup>]", "GBM variance [theory]", "OU mean [theory]", "OU variance [theory]"],
    pick.map((j) => {
      const s = res.cS[j], x = res.cX[j], t = sim.times[j];
      return [g(t, 3), cell(s.mean, gbm.mean(cfg, t)), cell(s.variance, gbm.variance(cfg, t)), cell(x.mean, ou.mean(cfg, t)), cell(x.variance, ou.variance(cfg, t))];
    }), "compact");
  const sT = res.cS[K], xT = res.cX[K];
  $("momNote").innerHTML =
    `Monte Carlo error at t = ${g(T, 3)} with m = ${fmtInt(cfg.m)} paths: standard error of the GBM mean about ${g(sT.seMean, 2)} and of its variance about ${g(sT.seVar, 2)}; ` +
    `of the OU mean about ${g(xT.seMean, 2)} and of its variance about ${g(xT.seVar, 2)}. ` +
    `The GBM variance has a larger relative error because the log-normal distribution is skewed and heavy-tailed.`;

  const typ = KS_TYPICAL / Math.sqrt(cfg.m);
  $("distTable").innerHTML = table(["Quantity at time T", "GBM S<sub>T</sub>", "OU X<sub>T</sub>"], [
    ["Median [theory]", cell(sT.q50, gbm.quantile(cfg, T, 0.5)), cell(xT.q50, ou.quantile(cfg, T, 0.5))],
    ["5% and 95% quantiles [theory]", `${g(sT.q05)}, ${g(sT.q95)} <span class="text-muted">[${g(gbm.quantile(cfg, T, 0.05))}, ${g(gbm.quantile(cfg, T, 0.95))}]</span>`,
      `${g(xT.q05)}, ${g(xT.q95)} <span class="text-muted">[${g(ou.quantile(cfg, T, 0.05))}, ${g(ou.quantile(cfg, T, 0.95))}]</span>`],
    ["KS distance to the theoretical law", `${g(res.ksS, 3)} (log-normal)`, `${g(res.ksX, 3)} (normal)`],
    ["Typical KS size 0.87/&radic;m", g(typ, 2), g(typ, 2)],
    ["Paths below 0 at time T", fmtInt(res.negS), fmtInt(res.negX)],
  ], "compact");

  // sample paths with theoretical mean and 5-95% band
  const tg = Array.from({ length: 201 }, (_, i) => (T * i) / 200), tg1 = tg.slice(1);
  const pathChart = (cv, paths, proc, title, ylabel, extra) => {
    const series = paths.map((pts, j) => ({ name: j === 0 ? `${paths.length} paths` : undefined, color: fnColor(j + 1), width: 1, alpha: 0.75, pts }));
    series.push({ name: "theoretical mean", color: PAL.red, dash: true, width: 2, pts: tg.map((t) => [t, proc.mean(cfg, t)]) });
    series.push({ name: "5% and 95% quantiles", color: PAL.orange, dash: true, width: 1.5, pts: tg1.map((t) => [t, proc.quantile(cfg, t, 0.05)]) });
    series.push({ color: PAL.orange, dash: true, width: 1.5, pts: tg1.map((t) => [t, proc.quantile(cfg, t, 0.95)]) });
    if (extra) series.push(extra);
    plot(cv, { title, xlabel: "t", ylabel, xmin: 0, xmax: T, series });
  };
  pathChart($("cvGbmPaths"), sim.pathsS, gbm, "Geometric Brownian motion S(t)", "S(t)");
  pathChart($("cvOuPaths"), sim.pathsX, ou, "Ornstein–Uhlenbeck process X(t)", "X(t)",
    { name: "long-run mean x̄", color: PAL.main, width: 1.5, pts: [[0, cfg.xbar], [T, cfg.xbar]] });

  // means and variances against time
  plot($("cvMean"), {
    title: "Sample mean against theory", xlabel: "t", ylabel: "mean", xmin: 0, xmax: T,
    series: [
      { name: "GBM sample", color: PAL.main, width: 2, markers: true, size: 2, pts: res.cS.map((c) => [c.t, c.mean]) },
      { name: "GBM theory", color: PAL.red, dash: true, width: 1.5, pts: tg.map((t) => [t, gbm.mean(cfg, t)]) },
      { name: "OU sample", color: PAL.green, width: 2, markers: true, size: 2, pts: res.cX.map((c) => [c.t, c.mean]) },
      { name: "OU theory", color: PAL.orange, dash: true, width: 1.5, pts: tg.map((t) => [t, ou.mean(cfg, t)]) },
    ],
  });
  plot($("cvVar"), {
    title: "Sample variance against theory", xlabel: "t", ylabel: "variance (log scale)", xmin: 0, xmax: T, ylog: true,
    series: [
      { name: "GBM sample", color: PAL.main, width: 2, markers: true, size: 2, pts: res.cS.slice(1).map((c) => [c.t, c.variance]) },
      { name: "GBM theory", color: PAL.red, dash: true, width: 1.5, pts: tg1.map((t) => [t, gbm.variance(cfg, t)]) },
      { name: "OU sample", color: PAL.green, width: 2, markers: true, size: 2, pts: res.cX.slice(1).map((c) => [c.t, c.variance]) },
      { name: "OU theory", color: PAL.orange, dash: true, width: 1.5, pts: tg1.map((t) => [t, ou.variance(cfg, t)]) },
      { name: "σ²/(2θ)", color: PAL.blue, dash: true, width: 1.5, pts: [[0, (cfg.sigX * cfg.sigX) / (2 * cfg.theta)], [T, (cfg.sigX * cfg.sigX) / (2 * cfg.theta)]] },
    ],
  });

  // distributions at time T
  const ST = sim.snapS[K], XT = sim.snapX[K];
  const muL = gbm.logMean(cfg, T), sdL = cfg.sigS * Math.sqrt(T);
  const hiS = gbm.quantile(cfg, T, 0.995), gS = Array.from({ length: 301 }, (_, i) => (hiS * (i + 0.5)) / 301);
  plot($("cvGbmHist"), {
    title: `Distribution of S(T), T = ${g(T, 3)}`, xlabel: "s", ylabel: "density", xmin: 0, xmax: hiS, ymin: 0,
    series: [
      { name: "histogram", color: PAL.main, width: 1.5, pts: histDensity(ST, 0, hiS, 50) },
      { name: "log-normal density", color: PAL.red, dash: true, width: 2, pts: gS.map((s) => [s, normPdf((Math.log(s) - muL) / sdL) / (s * sdL)]) },
    ],
  });
  const mX = ou.mean(cfg, T), sdX = Math.sqrt(ou.variance(cfg, T)), loX = mX - 4 * sdX, hiX = mX + 4 * sdX;
  const gX = Array.from({ length: 301 }, (_, i) => loX + ((hiX - loX) * i) / 300);
  plot($("cvOuHist"), {
    title: `Distribution of X(T), T = ${g(T, 3)}`, xlabel: "x", ylabel: "density", xmin: loX, xmax: hiX, ymin: 0,
    series: [
      { name: "histogram", color: PAL.main, width: 1.5, pts: histDensity(XT, loX, hiX, 50) },
      { name: "normal density", color: PAL.red, dash: true, width: 2, pts: gX.map((x) => [x, normPdf((x - mX) / sdX) / sdX]) },
    ],
  });

  // values quoted in the Discussion
  $("dT").textContent = g(T, 3);
  $("dGbmVar").textContent = g(sT.variance, 3);
  $("dGbmVarTh").textContent = g(gbm.variance(cfg, T), 3);
  $("dOuVar").textContent = g(xT.variance, 3);
  $("dOuVarTh").textContent = g(ou.variance(cfg, T), 3);
  $("dOuStat").textContent = g((cfg.sigX * cfg.sigX) / (2 * cfg.theta), 3);
  $("dHalf").textContent = g(Math.LN2 / cfg.theta, 3);
  $("dRst").textContent = g(res.rST, 2);
}

/* ---- Exercise 2 ---- */

function renderPoissonLimit(lams, out) {
  const k = out.k;
  const headers = ["n", "p<sub>i</sub> = &lambda;<sub>i</sub>/n", "d<sub>TV</sub> joint (exact)", "Bound nP(1 &minus; e<sup>&minus;P</sup>)", "n &middot; d<sub>TV</sub>",
                   "d<sub>TV</sub> of X<sub>1</sub> alone", "P(all X<sub>i</sub> = 0) [e<sup>&minus;&Lambda;</sup>]"];
  if (k > 1) headers.push("Corr(X<sub>1</sub>, X<sub>2</sub>)");
  $("poisTable").innerHTML = table(headers, out.rows.map((r) => {
    const row = [fmtInt(r.n), lams.map((l) => g(l / r.n, 3)).join(", "), ge(r.tv), ge(r.bound), g(r.n * r.tv, 4), ge(r.tvMarg), cell(r.pZero, Math.exp(-out.Lam), 5)];
    if (k > 1) row.push(g(r.corr12, 3));
    return row;
  }), "compact");

  // pmf of X_1 for three values of n against Poisson(lambda_1)
  const valid = out.rows.map((r) => r.n);
  const chosen = [...new Set([valid[0], valid.find((n) => n >= 4 * valid[0]) ?? valid[1], 1000])].filter((n) => valid.includes(n));
  const xMax = Math.min(out.K1, Math.ceil(lams[0] + 4 * Math.sqrt(lams[0]) + 2));
  const series = chosen.map((n, j) => {
    const r = out.rows.find((q) => q.n === n);
    return { name: `Bin(${n}, λ₁/${n})`, color: `hsl(210, 75%, ${70 - 22 * j}%)`, width: 1.5, markers: true, pts: r.pmfB.slice(0, xMax + 1).map((p, x) => [x, p]) };
  });
  series.push({ name: `Poisson(${g(lams[0], 3)})`, color: PAL.red, dash: true, width: 2, markers: true, pts: out.pmfP.slice(0, xMax + 1).map((p, x) => [x, p]) });
  plot($("cvPmf"), { title: "Distribution of X₁ (count of category 1)", xlabel: "x", ylabel: "P(X₁ = x)", xmin: 0, xmax: xMax, ymin: 0, series });

  plot($("cvTv"), {
    title: "Total variation distance against n", xlabel: "n (log scale)", ylabel: "distance (log scale)", xlog: true, ylog: true,
    series: [
      { name: "joint (X₁, …, Xₖ)", color: PAL.main, width: 2, markers: true, pts: out.rows.map((r) => [r.n, r.tv]) },
      { name: "X₁ alone", color: PAL.green, width: 1.5, markers: true, pts: out.rows.map((r) => [r.n, r.tvMarg]) },
      { name: "bound nP(1 − e^(−P))", color: PAL.red, dash: true, width: 1.5, pts: out.rows.map((r) => [r.n, r.bound]) },
    ],
  });

  const r100 = out.rows.find((r) => r.n === 100), last = out.rows[out.rows.length - 1];
  $("dTv100").textContent = r100 ? ge(r100.tv) : "n/a";
  $("dBound100").textContent = r100 ? ge(r100.bound) : "n/a";
  $("dNtv").textContent = g(last.n * last.tv, 3);
  $("dNmax").textContent = fmtInt(last.n);
}

/* ---- Exercise 3 ---- */

function renderInequalities() {
  const aList = [1.5, 2, 4], kList = [1.5, 2, 3];
  $("markovTable").innerHTML = table(
    ["Distribution (E[X] = 1)", ...aList.map((a) => `P(X &ge; ${a}) <span class="text-muted">[bound ${g(1 / a, 3)}]</span>`)],
    MARKOV.map((d) => [d.name, ...aList.map((a) => g(d.tail(a), 4))]), "compact");
  $("chebTable").innerHTML = table(
    ["Distribution", ...kList.map((k) => `P(|X &minus; &mu;| &ge; ${k}&sigma;) <span class="text-muted">[bound ${g(1 / (k * k), 3)}]</span>`)],
    CHEB.map((d) => [d.name, ...kList.map((k) => g(d.tail(k), 4))]), "compact");

  const ag = Array.from({ length: 701 }, (_, i) => 1 + (7 * i) / 700);
  plot($("cvMarkov"), {
    title: "Markov: P(X ≥ a) against E[X]/a", xlabel: "a / E[X]", ylabel: "probability (log scale)", xmin: 1, xmax: 8, ymin: 1e-4, ymax: 1.2, ylog: true,
    series: [
      ...MARKOV.map((d, j) => ({ name: d.short, color: TAIL_COLORS[j], width: 1.8, pts: ag.map((a) => [a, d.tail(a)]) })),
      { name: "bound E[X]/a", color: PAL.red, dash: true, width: 2, pts: ag.map((a) => [a, 1 / a]) },
    ],
  });
  const kg = Array.from({ length: 501 }, (_, i) => 1 + (5 * i) / 500);
  plot($("cvCheb"), {
    title: "Chebyshev: P(|X − μ| ≥ kσ) against 1/k²", xlabel: "k", ylabel: "probability (log scale)", xmin: 1, xmax: 6, ymin: 1e-5, ymax: 1.2, ylog: true,
    series: [
      ...CHEB.map((d, j) => ({ name: d.short, color: TAIL_COLORS[j], width: 1.8, pts: kg.map((k) => [k, d.tail(k)]) })),
      { name: "bound 1/k²", color: PAL.red, dash: true, width: 2, pts: kg.map((k) => [k, 1 / (k * k)]) },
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

function parseConfig() {
  const c = {
    seed: readNumber("seedInput"), m: readNumber("mInput"), T: readNumber("tInput"), steps: readNumber("stepsInput"),
    incr: $("incrSelect").value, scheme: $("schemeSelect").value,
    S0: readNumber("s0Input"), mu: readNumber("muInput"), sigS: readNumber("sigSInput"),
    X0: readNumber("x0Input"), theta: readNumber("thetaInput"), xbar: readNumber("xbarInput"), sigX: readNumber("sigXInput"),
  };
  if (!Number.isInteger(c.seed) || c.seed < 0 || c.seed > 4294967295) return "The seed must be an integer between 0 and 4294967295.";
  if (!Number.isInteger(c.m) || c.m < 100 || c.m > 5000) return "The number of paths m must be an integer between 100 and 5000.";
  if (!(c.T > 0 && c.T <= 20)) return "The horizon T must be a number greater than 0 and at most 20.";
  if (!Number.isInteger(c.steps) || c.steps < 10 || c.steps > 5000) return "The number of slots n must be an integer between 10 and 5000.";
  if (c.T / c.steps > 0.1) return "The step δ = T/n must be at most 0.1: increase n or reduce T.";
  if (c.m * c.steps > 5e6) return "The product m·n must be at most 5,000,000.";
  if (!(c.S0 > 0 && c.S0 <= 1000)) return "S₀ must be a number greater than 0 and at most 1000.";
  if (!(c.mu >= -1 && c.mu <= 1)) return "The drift μ must be a number between −1 and 1.";
  if (!(c.sigS > 0 && c.sigS <= 1)) return "The volatility σ_S must be a number greater than 0 and at most 1.";
  if (!(Math.abs(c.X0) <= 1000)) return "X₀ must be a number between −1000 and 1000.";
  if (!(c.theta > 0 && c.theta <= 10)) return "The reversion speed θ must be a number greater than 0 and at most 10.";
  if (!(Math.abs(c.xbar) <= 1000)) return "The long-run mean x̄ must be a number between −1000 and 1000.";
  if (!(c.sigX > 0 && c.sigX <= 10)) return "The volatility σ_X must be a number greater than 0 and at most 10.";
  return c;
}

function parseLambdas() {
  const raw = String($("lambdaInput").value).trim();
  if (raw === "") return "Enter between 1 and 3 values of λ, separated by commas.";
  const tok = raw.split(/[\s,;]+/).filter((t) => t !== "");
  if (tok.length < 1 || tok.length > 3) return "Enter between 1 and 3 values of λ, separated by commas.";
  const lams = tok.map(Number);
  if (lams.some((v) => !Number.isFinite(v) || v <= 0)) return "Every λ must be a number greater than 0 (use a dot as decimal separator).";
  if (lams.reduce((s, v) => s + v, 0) > 20) return "The sum Λ of the values of λ must be at most 20.";
  return lams;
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
    const sim = await simulateDiffusions(cfg);
    renderDiffusions(sim, analyseDiffusions(sim, cfg), cfg);
    $("simStatus").textContent = `Done in ${((performance.now() - t0) / 1000).toFixed(1)} s.`;
  } catch (err) {
    showMsg("jsError", "Error during the computation: " + err.message);
  }
  running = false;
  $("btnRun").disabled = false; $("btnSeed").disabled = false;
}

function runPoisson() {
  const lams = parseLambdas();
  if (typeof lams === "string") { showMsg("poisError", lams); return; }
  hideMsg("poisError");
  const t0 = performance.now();
  try {
    renderPoissonLimit(lams, poissonLimit(lams));
    $("poisStatus").textContent = `Done in ${((performance.now() - t0) / 1000).toFixed(1)} s.`;
  } catch (err) {
    showMsg("jsError", "Error during the computation: " + err.message);
  }
}

const randomSeed = () => String(crypto.getRandomValues(new Uint32Array(1))[0] >>> 1);

function init() {
  $("btnRun").addEventListener("click", run);
  $("btnSeed").addEventListener("click", () => { $("seedInput").value = randomSeed(); run(); });
  $("btnPois").addEventListener("click", runPoisson);
  try { renderInequalities(); } catch (err) { showMsg("jsError", "Error during the computation: " + err.message); }
  runPoisson();
  run();
}

document.addEventListener("DOMContentLoaded", init);
