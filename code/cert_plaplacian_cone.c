/* cert_plaplacian_cone.c
 *
 * Zero-libm, zero-FMA, zero-hwsqrt, zero-x87 C99 directed-rounding interval
 * certifier for:
 *   "Sharp Conical Lower Bounds and Large-p Asymptotics for the Fundamental
 *    Eigenvalue Ratio of One-Dimensional p-Laplacian Confining Convex Wells"
 *
 * Method:
 *   Uses MXCSR outward-rounded IEEE-754 binary64 interval arithmetic with
 *   rigorous 1D backward Riccati integration from tail barrier x = R down to
 *   x = 0 via adaptive degree-9 Taylor-jet (10th-order remainder) Picard-Lindelof
 *   enclosures across pure rational/polynomial charts, using exact binary64
 *   target coordinates, exact displacement intervals, 2D Picard chart-transfer
 *   boxes, and exact integer interval division:
 *   - For integer p in {2, 3, 4, 6, 8, 12, 16}: y = u'/u in x-chart (switching to x(y)
 *     when ihi(y) > -0.375), inverse x(y) chart near y = 0 (splitting at y = 0), and
 *     z = u/u' = 1/y in x-chart for y >= 1.0 (regular through z = 0).
 *   - For p = 3/2 (q = 3): g = |u'/u|^(1/2) sgn(u'/u) in x-chart, inverse
 *     x(g) chart near g = 0 up to g = 1.0, and inverse x(eta) chart with
 *     eta = g^(-1/2) from eta = 1.0 down to eta = 0.0 (regular through eta = 0).
 *
 *   Rigorous Picone-Riccati barrier certificates:
 *   - Tail upper bound on true y_0(R) (resp. g_0(R) for p=3/2): if V(R)-lam > p-1,
 *     exterior negativity forces y_0(R) < -1 (resp. g_0(R) < -1) whenever lam >= lam_0.
 *     Backward integration from -1 reaching a negative Neumann endpoint or a
 *     pole-free Dirichlet endpoint at x = 0 proves lam < lam_0 (CERT_LT).
 *   - Tail lower bound on true y_0(R) (resp. g_0(R)): on [R, R + Delta] (Delta = 1
 *     for quartic x^4, Delta = 4 otherwise), choose integer B >= 2 with B^(1/(p-1)) > 2/Delta
 *     satisfying (p-1) B^p >= 2(V(R+Delta)-lam) (or B^3 >= 4(V(R+Delta)-lam) for p=3/2).
 *     Finite-distance blowup forces y_0(R) > -B (resp. g_0(R) > -B) whenever lam <= lam_0.
 *     Backward integration from -B crossing y = 0 / g = 0 at x >= 0 (Neumann) or
 *     reaching a pole z = 0 / eta = 0 at x > 0 (Dirichlet) proves lam > lam_0 (CERT_GT).
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ==================== MXCSR Directed Rounding (Zero-libm) ==================== */

static unsigned int get_mxcsr(void) {
    unsigned int m = 0;
    __asm__ volatile ("stmxcsr %0" : "=m"(m));
    return m;
}

static void set_mxcsr(unsigned int m) {
    __asm__ volatile ("ldmxcsr %0" : : "m"(m));
}

static int g_bad = 0;

static int verify_mxcsr_round_up(void) {
    unsigned int m = get_mxcsr();
    return ((m & 0x6000u) == 0x4000u) && ((m & 0x8040u) == 0u);
}

static int verify_mxcsr_round_near(void) {
    unsigned int m = get_mxcsr();
    return ((m & 0x6000u) == 0x0000u) && ((m & 0x8040u) == 0u);
}

static __attribute__((noinline)) void set_round_up(void) {
    unsigned int m = get_mxcsr();
    m = (m & ~0x6000u) | 0x4000u; /* RC = +inf */
    set_mxcsr(m);
    if (!verify_mxcsr_round_up()) g_bad = 1;
}

static __attribute__((noinline)) void set_round_near(void) {
    unsigned int m = get_mxcsr();
    m = (m & ~0x6000u); /* RC = nearest-even */
    set_mxcsr(m);
    if (!verify_mxcsr_round_near()) g_bad = 1;
}

/* ==================== Directed-Rounding Interval Arithmetic ==================== */

typedef struct { double n, h; } I; /* represents [-n, h] under RC = +inf */

static double dmax(double a, double b) { return a > b ? a : b; }
static double dmin(double a, double b) { return a < b ? a : b; }
static double dabs(double a) { return a < 0.0 ? -a : a; }

static I ipt(double x) {
    I r; r.n = -x; r.h = x;
    if (!(x <= 1e300 && x >= -1e300)) g_bad = 1;
    return r;
}

static I iiv(double a, double b) {
    I r; r.n = -a; r.h = b;
    if (!(a <= b && a >= -1e300 && b <= 1e300)) g_bad = 1;
    return r;
}

static double ilo(I a) { return -a.n; }
static double ihi(I a) { return a.h; }
static double imag(I a) { return dmax(dabs(a.n), dabs(a.h)); }

static __attribute__((noinline)) double imid(I a) {
    double m;
    set_round_near();
    m = 0.5 * (a.h - a.n);
    set_round_up();
    return m;
}

static I iadd(I a, I b) {
    I r; r.n = a.n + b.n; r.h = a.h + b.h;
    if (!(r.n <= 1e300 && r.h <= 1e300)) g_bad = 1;
    return r;
}

static I ineg(I a) { I r; r.n = a.h; r.h = a.n; return r; }
static I isub(I a, I b) { return iadd(a, ineg(b)); }

static I imul(I a, I b) {
    I r;
    double an = a.n, ah = a.h, bn = b.n, bh = b.h;
    r.h = dmax(dmax(an * bn, ah * bh), dmax((-an) * bh, ah * (-bn)));
    r.n = dmax(dmax(an * (-bn), (-ah) * bh), dmax(an * bh, ah * bn));
    if (!(r.n <= 1e300 && r.h <= 1e300)) g_bad = 1;
    return r;
}

static I isq(I a) {
    I r;
    double lo = -a.n, hi = a.h;
    if (lo >= 0.0) {
        r.h = hi * hi;
        r.n = (-lo) * lo;
    } else if (hi <= 0.0) {
        r.h = (-lo) * (-lo);
        r.n = (-hi) * hi;
    } else {
        double m = dmax(-lo, hi);
        r.n = 0.0;
        r.h = m * m;
    }
    if (!(r.n <= 1e300 && r.h <= 1e300)) g_bad = 1;
    return r;
}

static I ipow_int(I a, int e) {
    I res = ipt(1.0);
    I base = a;
    int k = e;
    if (e == 0) return res;
    if (e == 1) return a;
    if (e == 2) return isq(a);
    while (k > 0) {
        if (k & 1) res = imul(res, base);
        k >>= 1;
        if (k > 0) base = isq(base);
    }
    return res;
}

static I iinv_safe(I a, int *step_bad) {
    I r;
    if (!(-a.n > 0.0 || a.h < 0.0)) {
        *step_bad = 1;
        r.n = r.h = 1e10;
        return r;
    }
    r.h = 1.0 / (-a.n);
    r.n = (-1.0) / a.h;
    if (!(r.n <= 1e300 && r.h <= 1e300)) {
        *step_bad = 1;
        r.n = r.h = 1e10;
    }
    return r;
}

static I idiv_safe(I a, I b, int *step_bad) {
    return imul(a, iinv_safe(b, step_bad));
}

static I isym(double r) { return iiv(-r, r); }

/* ==================== Taylor Jet Arithmetic (Order 9) ==================== */

#define ORD 9
#define JET_N (ORD + 2)

typedef struct {
    I c[JET_N];
} Jet;

static Jet jconst(I val, int deg) {
    Jet r;
    int k;
    r.c[0] = val;
    for (k = 1; k <= deg; k++) r.c[k] = ipt(0.0);
    return r;
}

static Jet jadd(const Jet *a, const Jet *b, int deg) {
    Jet r;
    int k;
    for (k = 0; k <= deg; k++) r.c[k] = iadd(a->c[k], b->c[k]);
    return r;
}

static Jet jsub(const Jet *a, const Jet *b, int deg) {
    Jet r;
    int k;
    for (k = 0; k <= deg; k++) r.c[k] = isub(a->c[k], b->c[k]);
    return r;
}

static Jet jneg(const Jet *a, int deg) {
    Jet r;
    int k;
    for (k = 0; k <= deg; k++) r.c[k] = ineg(a->c[k]);
    return r;
}

static Jet jscale(const Jet *a, double s, int deg) {
    Jet r;
    I si = ipt(s);
    int k;
    for (k = 0; k <= deg; k++) r.c[k] = imul(a->c[k], si);
    return r;
}

static Jet jdiv_int(const Jet *a, int denom, int deg, int *step_bad) {
    Jet r;
    I di = ipt((double)denom);
    int k;
    for (k = 0; k <= deg; k++) r.c[k] = idiv_safe(a->c[k], di, step_bad);
    return r;
}

static Jet jmul(const Jet *a, const Jet *b, int deg) {
    Jet r;
    int k, j;
    for (k = 0; k <= deg; k++) {
        I s = ipt(0.0);
        for (j = 0; j <= k; j++) {
            s = iadd(s, imul(a->c[j], b->c[k - j]));
        }
        r.c[k] = s;
    }
    return r;
}

static Jet jdiv_safe(const Jet *a, const Jet *b, int deg, int *step_bad) {
    Jet r;
    I inv0 = iinv_safe(b->c[0], step_bad);
    int k, j;
    if (*step_bad) return jconst(ipt(0.0), deg);
    r.c[0] = imul(a->c[0], inv0);
    for (k = 1; k <= deg; k++) {
        I s = a->c[k];
        for (j = 1; j <= k; j++) {
            s = isub(s, imul(b->c[j], r.c[k - j]));
        }
        r.c[k] = imul(s, inv0);
        if (*step_bad) return r;
    }
    return r;
}

static Jet jpow_int(const Jet *a, int e, int deg) {
    Jet res = jconst(ipt(1.0), deg);
    Jet base = *a;
    int k = e;
    if (e == 0) return res;
    if (e == 1) {
        Jet r;
        int i;
        for (i = 0; i <= deg; i++) r.c[i] = a->c[i];
        return r;
    }
    while (k > 0) {
        if (k & 1) res = jmul(&res, &base, deg);
        k >>= 1;
        if (k > 0) base = jmul(&base, &base, deg);
    }
    return res;
}

/* ==================== Potential & ODE Context ==================== */

typedef enum {
    POT_CONE = 0,
    POT_QUAD = 1,
    POT_QUART = 2,
    POT_FLAT = 3
} PotKind;

typedef struct {
    PotKind kind;
    int p_num;      /* 3 for p=3/2, else p */
    int p_den;      /* 2 for p=3/2, else 1 */
    double lam;
    double R;
} OdeCtx;

static double eval_V_pt(PotKind kind, double x) {
    if (x <= 0.0) return 0.0;
    switch (kind) {
        case POT_CONE: return x;
        case POT_QUAD: return x * x;
        case POT_QUART: { double x2 = x * x; return x2 * x2; }
        case POT_FLAT: return x > 1.0 ? (x - 1.0) : 0.0;
    }
    return 0.0;
}

static I eval_V_iv(PotKind kind, I x_iv) {
    switch (kind) {
        case POT_CONE: return x_iv;
        case POT_QUAD: return isq(x_iv);
        case POT_QUART: { I x2 = isq(x_iv); return isq(x2); }
        case POT_FLAT:
            if (ilo(x_iv) >= 1.0) return isub(x_iv, ipt(1.0));
            if (ihi(x_iv) <= 1.0) return ipt(0.0);
            return iiv(0.0, ihi(isub(x_iv, ipt(1.0))));
    }
    g_bad = 1;
    return ipt(0.0);
}

static Jet eval_V_jet(PotKind kind, const Jet *xj, int deg, int *step_bad) {
    switch (kind) {
        case POT_CONE: {
            Jet r;
            int k;
            for (k = 0; k <= deg; k++) r.c[k] = xj->c[k];
            return r;
        }
        case POT_QUAD:
            return jmul(xj, xj, deg);
        case POT_QUART: {
            Jet x2 = jmul(xj, xj, deg);
            return jmul(&x2, &x2, deg);
        }
        case POT_FLAT: {
            double xlo = ilo(xj->c[0]);
            double xhi = ihi(xj->c[0]);
            if (xlo < 1.0 && xhi > 1.0) {
                *step_bad = 1;
                return jconst(ipt(0.0), deg);
            }
            if (xhi <= 1.0 && xlo < 1.0) {
                return jconst(ipt(0.0), deg);
            }
            if (xlo >= 1.0 && xhi > 1.0) {
                Jet one = jconst(ipt(1.0), deg);
                return jsub(xj, &one, deg);
            }
            /* Point x == 1.0: V(1.0) = 0 on both sides; derivative c[1] picks branch for deg >= 1 */
            if (deg == 0) {
                return jconst(ipt(0.0), 0);
            }
            if (ihi(xj->c[1]) <= 0.0) return jconst(ipt(0.0), deg);
            if (ilo(xj->c[1]) >= 0.0) {
                Jet one = jconst(ipt(1.0), deg);
                return jsub(xj, &one, deg);
            }
            *step_bad = 1;
            return jconst(ipt(0.0), deg);
        }
    }
    *step_bad = 1;
    return jconst(ipt(0.0), deg);
}

typedef enum {
    CH_X_Y_NEG = 0, /* y(x), x decreasing, y < 0 (int p >= 2) */
    CH_Y_X     = 1, /* x(y), y increasing across 0 (int p >= 2) */
    CH_X_Y_POS = 2, /* y(x), x decreasing, y > 0 (int p >= 2) */
    CH_X_Z     = 3, /* z(x)=1/y, x decreasing (int p >= 2) */
    CH_X_G     = 4, /* g(x), x decreasing (p = 3/2) */
    CH_G_X     = 5, /* x(g), g increasing across 0 to 1 (p = 3/2) */
    CH_ETA_X   = 6  /* x(eta), eta decreasing from 1 to 0 (p = 3/2) */
} ChartKind;

static Jet eval_rhs_jet(ChartKind ch, const Jet *t, const Jet *w, int deg,
                        const OdeCtx *ctx, int *step_bad) {
    int pi = ctx->p_num;
    Jet lam_j = jconst(ipt(ctx->lam), deg);
    switch (ch) {
        case CH_X_Y_NEG: {
            /* x(tau) = x0 - tau => t = x, dt/dtau = -1; dy/dtau = -((V-lam)/((p-1)(-y)^(p-2)) - y^2) */
            if (ihi(w->c[0]) >= 0.0) { *step_bad = 1; return jconst(ipt(0.0), deg); }
            Jet Vj = eval_V_jet(ctx->kind, t, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet Vml = jsub(&Vj, &lam_j, deg);
            Jet ny = jneg(w, deg);
            Jet nyp = jpow_int(&ny, pi - 2, deg);
            Jet den = jscale(&nyp, (double)(pi - 1), deg);
            Jet term1 = jdiv_safe(&Vml, &den, deg, step_bad);
            Jet y2 = jmul(w, w, deg);
            Jet dydx = jsub(&term1, &y2, deg);
            return jneg(&dydx, deg);
        }
        case CH_Y_X: {
            /* y increasing: dx/dy = ((p-1)*|y|^(p-2)) / (V(x) - lam - (p-1)*|y|^p) */
            Jet ay;
            if (ilo(t->c[0]) >= 0.0) {
                int k; for (k = 0; k <= deg; k++) ay.c[k] = t->c[k];
            } else if (ihi(t->c[0]) <= 0.0) {
                ay = jneg(t, deg);
            } else {
                *step_bad = 1;
                return jconst(ipt(0.0), deg);
            }
            Jet aym2 = jpow_int(&ay, pi - 2, deg);
            Jet num = jscale(&aym2, (double)(pi - 1), deg);
            Jet ayp = jmul(&aym2, &ay, deg);
            ayp = jmul(&ayp, &ay, deg);
            Jet subp = jscale(&ayp, (double)(pi - 1), deg);
            Jet Vj = eval_V_jet(ctx->kind, w, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet Vml = jsub(&Vj, &lam_j, deg);
            Jet den = jsub(&Vml, &subp, deg);
            if (ihi(den.c[0]) >= 0.0) { *step_bad = 1; return jconst(ipt(0.0), deg); }
            return jdiv_safe(&num, &den, deg, step_bad);
        }
        case CH_X_Y_POS: {
            if (ilo(w->c[0]) <= 0.0) { *step_bad = 1; return jconst(ipt(0.0), deg); }
            Jet Vj = eval_V_jet(ctx->kind, t, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet Vml = jsub(&Vj, &lam_j, deg);
            Jet yp = jpow_int(w, pi - 2, deg);
            Jet den = jscale(&yp, (double)(pi - 1), deg);
            Jet term1 = jdiv_safe(&Vml, &den, deg, step_bad);
            Jet y2 = jmul(w, w, deg);
            Jet dydx = jsub(&term1, &y2, deg);
            return jneg(&dydx, deg);
        }
        case CH_X_Z: {
            /* dz/dtau = -(1 - (V(x)-lam)*z^p/(p-1)) */
            Jet Vj = eval_V_jet(ctx->kind, t, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet Vml = jsub(&Vj, &lam_j, deg);
            Jet zp = jpow_int(w, pi, deg);
            Jet prod = jmul(&Vml, &zp, deg);
            Jet term = jdiv_int(&prod, pi - 1, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet one = jconst(ipt(1.0), deg);
            Jet dzdx = jsub(&one, &term, deg);
            return jneg(&dzdx, deg);
        }
        case CH_X_G: {
            /* p=3/2: dg/dtau = -(V(x)-lam - 0.5*|g|^3) */
            Jet Vj = eval_V_jet(ctx->kind, t, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet Vml = jsub(&Vj, &lam_j, deg);
            Jet g3 = jpow_int(w, 3, deg);
            Jet half_g3 = jscale(&g3, 0.5, deg);
            Jet dgdx;
            if (ilo(w->c[0]) >= 0.0) {
                dgdx = jsub(&Vml, &half_g3, deg);
            } else if (ihi(w->c[0]) <= 0.0) {
                dgdx = jadd(&Vml, &half_g3, deg);
            } else {
                *step_bad = 1;
                return jconst(ipt(0.0), deg);
            }
            return jneg(&dgdx, deg);
        }
        case CH_G_X: {
            /* p=3/2: dx/dg = 1 / (V(x)-lam - 0.5*|g|^3) */
            Jet Vj = eval_V_jet(ctx->kind, w, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet Vml = jsub(&Vj, &lam_j, deg);
            Jet g3 = jpow_int(t, 3, deg);
            Jet half_g3 = jscale(&g3, 0.5, deg);
            Jet den;
            if (ilo(t->c[0]) >= 0.0) {
                den = jsub(&Vml, &half_g3, deg);
            } else if (ihi(t->c[0]) <= 0.0) {
                den = jadd(&Vml, &half_g3, deg);
            } else {
                *step_bad = 1;
                return jconst(ipt(0.0), deg);
            }
            if (ihi(den.c[0]) >= 0.0) { *step_bad = 1; return jconst(ipt(0.0), deg); }
            Jet one = jconst(ipt(1.0), deg);
            return jdiv_safe(&one, &den, deg, step_bad);
        }
        case CH_ETA_X: {
            /* p=3/2, eta decreasing (t_dir = -1): dx/dtau = -4*eta^3 / (1 - 2*(V(x)-lam)*eta^6) */
            Jet Vj = eval_V_jet(ctx->kind, w, deg, step_bad);
            if (*step_bad) return jconst(ipt(0.0), deg);
            Jet Vml = jsub(&Vj, &lam_j, deg);
            Jet e3 = jpow_int(t, 3, deg);
            Jet e6 = jmul(&e3, &e3, deg);
            Jet num = jscale(&e3, -4.0, deg);
            Jet prod = jmul(&Vml, &e6, deg);
            Jet two_prod = jscale(&prod, 2.0, deg);
            Jet one = jconst(ipt(1.0), deg);
            Jet den = jsub(&one, &two_prod, deg);
            if (ilo(den.c[0]) <= 0.0) { *step_bad = 1; return jconst(ipt(0.0), deg); }
            return jdiv_safe(&num, &den, deg, step_bad);
        }
    }
    *step_bad = 1;
    return jconst(ipt(0.0), deg);
}

static I horner_jet(const Jet *j, int deg, I h) {
    I acc = j->c[deg];
    int k;
    for (k = deg - 1; k >= 0; k--) {
        acc = iadd(j->c[k], imul(h, acc));
    }
    return acc;
}

/* ==================== Adaptive Picard-Lindelof Taylor-9 Step ==================== */

static int ode_step_pt(ChartKind ch, double t0, double t1, double t_dir, double w0_pt,
                       const OdeCtx *ctx, I *w_next, I *w_box_out) {
    I w0 = ipt(w0_pt);
    I tau_iv, tau_box, h_pow, rem, Pbox, B, F0, Bpic, wn;
    Jet Tpt, Wpt, Tbox, Wbox;
    double rad, lo_m, hi_m;
    int k, step_bad = 0;

    if (t_dir > 0.0) {
        if (!(t1 > t0)) return 0;
        tau_iv = isub(ipt(t1), ipt(t0));
    } else {
        if (!(t1 < t0)) return 0;
        tau_iv = isub(ipt(t0), ipt(t1));
    }
    if (!(ilo(tau_iv) > 0.0)) return 0;
    tau_box = iiv(0.0, ihi(tau_iv));

    Tpt = jconst(ipt(t0), ORD);
    Tpt.c[1] = ipt(t_dir);
    Wpt = jconst(w0, ORD);

    for (k = 0; k < ORD; k++) {
        Jet Fj = eval_rhs_jet(ch, &Tpt, &Wpt, k, ctx, &step_bad);
        if (step_bad) return 0;
        Wpt.c[k + 1] = idiv_safe(Fj.c[k], ipt((double)(k + 1)), &step_bad);
        if (step_bad) return 0;
    }

    Pbox = horner_jet(&Wpt, ORD, tau_box);
    rad = dmax(1e-13, 1e-6 * (ihi(Pbox) - ilo(Pbox)) + 1e-9 * ihi(tau_iv) * imag(Wpt.c[1]));
    B = iadd(Pbox, isym(rad));

    Tbox = jconst((t_dir > 0.0) ? iiv(t0, t1) : iiv(t1, t0), ORD + 1);
    Tbox.c[1] = ipt(t_dir);

    /* Verify Picard-Lindelof inclusion on [0, |t1 - t0|] */
    {
        Jet B0 = jconst(B, 0);
        Jet T0 = jconst(Tbox.c[0], 0);
        Jet Fb = eval_rhs_jet(ch, &T0, &B0, 0, ctx, &step_bad);
        if (step_bad) return 0;
        F0 = Fb.c[0];
        Bpic = iadd(w0, imul(tau_box, F0));
        if (!(ilo(Bpic) >= ilo(B) && ihi(Bpic) <= ihi(B))) {
            double bw = ihi(Bpic) - ilo(Bpic);
            B = iadd(Bpic, isym(dmax(1e-13, 0.25 * bw)));
            B0 = jconst(B, 0);
            Fb = eval_rhs_jet(ch, &T0, &B0, 0, ctx, &step_bad);
            if (step_bad) return 0;
            F0 = Fb.c[0];
            Bpic = iadd(w0, imul(tau_box, F0));
            if (!(ilo(Bpic) >= ilo(B) && ihi(Bpic) <= ihi(B))) {
                return 0;
            }
        }
    }

    /* Compute Taylor-jet remainder on proved box B using exact displacement interval tau_iv */
    Wbox = jconst(B, ORD + 1);
    for (k = 0; k <= ORD; k++) {
        Jet Fj = eval_rhs_jet(ch, &Tbox, &Wbox, k, ctx, &step_bad);
        if (step_bad) return 0;
        Wbox.c[k + 1] = idiv_safe(Fj.c[k], ipt((double)(k + 1)), &step_bad);
        if (step_bad) return 0;
    }

    h_pow = ipow_int(tau_iv, ORD + 1);
    rem = imul(Wbox.c[ORD + 1], h_pow);
    if (imag(rem) > 1e-12) return 0;

    wn = iadd(horner_jet(&Wpt, ORD, tau_iv), rem);
    lo_m = dmax(ilo(wn), ilo(B));
    hi_m = dmin(ihi(wn), ihi(B));
    if (lo_m > hi_m) return 0;

    *w_next = iiv(lo_m, hi_m);
    *w_box_out = B;
    return 1;
}

static int ode_step(ChartKind ch, double t0, double t_dir, I w0, double h_try, double t_limit,
                    const OdeCtx *ctx, double *t_next, I *w_next, I *w_box_out) {
    double lo = ilo(w0), hi = ihi(w0);
    I wn_lo, wn_hi, b_lo, b_hi, b_hull;
    double h_cur = h_try;
    int attempt;

    if (h_try <= 0.0) return 0;
    if ((t_dir > 0.0 && !(t0 < t_limit)) || (t_dir < 0.0 && !(t0 > t_limit))) return 0;

    for (attempt = 0; attempt < 48; attempt++) {
        double t1;
        set_round_near();
        if (t_dir > 0.0) {
            double cand = t0 + h_cur;
            t1 = (cand >= t_limit) ? t_limit : cand;
        } else {
            double cand = t0 - h_cur;
            t1 = (cand <= t_limit) ? t_limit : cand;
        }
        set_round_up();

        if ((t_dir > 0.0 && !(t1 > t0 && t1 <= t_limit)) ||
            (t_dir < 0.0 && !(t1 < t0 && t1 >= t_limit))) {
            t1 = t_limit;
            if ((t_dir > 0.0 && !(t1 > t0)) || (t_dir < 0.0 && !(t1 < t0))) return 0;
        }

        if (lo == hi) {
            if (ode_step_pt(ch, t0, t1, t_dir, lo, ctx, &wn_lo, &b_lo)) {
                *t_next = t1;
                *w_next = wn_lo;
                *w_box_out = b_lo;
                return 1;
            }
            h_cur *= 0.5;
            continue;
        }

        /* 1D monotonicity comparison: propagate point endpoints separately to exact target t1,
         * and verify smooth RHS on the entire hull [lo_box, hi_box] to guarantee uniqueness. */
        if (!ode_step_pt(ch, t0, t1, t_dir, lo, ctx, &wn_lo, &b_lo)) { h_cur *= 0.5; continue; }
        if (!ode_step_pt(ch, t0, t1, t_dir, hi, ctx, &wn_hi, &b_hi)) { h_cur *= 0.5; continue; }

        b_hull = iiv(dmin(ilo(b_lo), ilo(b_hi)), dmax(ihi(b_lo), ihi(b_hi)));
        {
            Jet T0 = jconst((t_dir > 0.0) ? iiv(t0, t1) : iiv(t1, t0), 0);
            Jet Bh = jconst(b_hull, 0);
            int step_bad = 0;
            (void)eval_rhs_jet(ch, &T0, &Bh, 0, ctx, &step_bad);
            if (step_bad) { h_cur *= 0.5; continue; }
        }
        if (ilo(wn_lo) > ihi(wn_hi)) return 0;
        *t_next = t1;
        *w_next = iiv(ilo(wn_lo), ihi(wn_hi));
        *w_box_out = b_hull;
        return 1;
    }
    return 0;
}

/* 2D Picard box chart transfer: given exact coordinate v_pt and interval u in u_iv,
 * choose representable u_pt = imid(u_iv) and enclose v(u_pt) via a 2D Picard box
 * U_box x V_box in target chart ch_new, certifying negative slope dv/du < 0
 * (strict orientation-reversing diffeomorphism). */
static int transfer_2d_picard(ChartKind ch_new, int new_t_dir, double v_pt, I u_iv,
                              const OdeCtx *ctx, double *u_pt_out, I *v_iv_out) {
    double u_lo = ilo(u_iv), u_hi = ihi(u_iv);
    double u_pt = imid(u_iv);
    I du_iv, du_hull, V_box, V_pic_hull, S;
    double rad;
    int it, sbad = 0;

    if (!(u_lo <= u_pt && u_pt <= u_hi)) return 0;
    if (u_lo == u_hi) {
        Jet Uj = jconst(u_iv, 0), Vj = jconst(ipt(v_pt), 0);
        Jet Rj = eval_rhs_jet(ch_new, &Uj, &Vj, 0, ctx, &sbad);
        if (sbad) return 0;
        S = (new_t_dir > 0) ? Rj.c[0] : ineg(Rj.c[0]);
        if (!(ihi(S) < 0.0)) return 0;
        *u_pt_out = u_pt;
        *v_iv_out = ipt(v_pt);
        return 1;
    }

    du_iv = isub(ipt(u_pt), u_iv);
    du_hull = iiv(dmin(0.0, ilo(du_iv)), dmax(0.0, ihi(du_iv)));

    {
        Jet Uj = jconst(u_iv, 0), Vj = jconst(ipt(v_pt), 0);
        Jet Rj = eval_rhs_jet(ch_new, &Uj, &Vj, 0, ctx, &sbad);
        if (sbad) return 0;
        S = (new_t_dir > 0) ? Rj.c[0] : ineg(Rj.c[0]);
        V_pic_hull = iadd(ipt(v_pt), imul(du_hull, S));
        rad = 1.5 * dmax(dabs(ilo(V_pic_hull) - v_pt), dabs(ihi(V_pic_hull) - v_pt)) + 1e-14;
    }

    for (it = 0; it < 20; it++) {
        Jet Uj = jconst(u_iv, 0);
        Jet Vj, Rj;
        sbad = 0;
        V_box = iadd(ipt(v_pt), isym(rad));
        Vj = jconst(V_box, 0);
        Rj = eval_rhs_jet(ch_new, &Uj, &Vj, 0, ctx, &sbad);
        if (sbad) { rad *= 0.5; continue; }
        S = (new_t_dir > 0) ? Rj.c[0] : ineg(Rj.c[0]);
        if (!(ihi(S) < 0.0)) return 0;
        V_pic_hull = iadd(ipt(v_pt), imul(du_hull, S));
        if (ilo(V_pic_hull) >= ilo(V_box) && ihi(V_pic_hull) <= ihi(V_box)) {
            I v_at_u = iadd(ipt(v_pt), imul(du_iv, S));
            double vlo = dmax(ilo(v_at_u), ilo(V_box));
            double vhi = dmin(ihi(v_at_u), ihi(V_box));
            if (vlo > vhi) return 0;
            *u_pt_out = u_pt;
            *v_iv_out = iiv(vlo, vhi);
            return 1;
        }
        rad = 1.5 * dmax(dabs(ilo(V_pic_hull) - v_pt), dabs(ihi(V_pic_hull) - v_pt)) + 1e-14;
    }
    return 0;
}

/* ==================== Rigorous Picone-Riccati Witness Checkers ==================== */

typedef enum {
    CERT_UNDECIDED = 0,
    CERT_LT = -1, /* proved lam < lam_0 */
    CERT_GT =  1  /* proved lam > lam_0 */
} CertDir;

/* Verify tail barrier assumptions and return initial negative state at x = R:
 * - want_dir == CERT_LT: return y_hi(R) = -1.0 (or g_hi(R) = -1.0), verifying V(R)-lam > p-1
 * - want_dir == CERT_GT: find integer B >= 2 satisfying finite-distance blowup on [R, R+Delta]
 */
static int verify_tail_start(const OdeCtx *ctx, CertDir want_dir, double *init_out) {
    double delta = (ctx->kind == POT_QUART) ? 1.0 : 4.0;
    I Vr = eval_V_iv(ctx->kind, ipt(ctx->R));
    I Vrd = eval_V_iv(ctx->kind, iadd(ipt(ctx->R), ipt(delta)));
    I lam_i = ipt(ctx->lam);
    I diffR = isub(Vr, lam_i);
    I diffRd = isub(Vrd, lam_i);

    if (ctx->p_den == 2) {
        /* p = 3/2, q = 3: need V(R)-lam > 0.5 for CERT_LT, and
         * B^2 > 2/delta and B^3 >= 4*(V(R+delta)-lam) for CERT_GT. */
        int B_min = (delta >= 2.0) ? 2 : 3;
        if (want_dir == CERT_LT) {
            if (ilo(diffR) <= 0.5) return 0;
            *init_out = -1.0;
            return 1;
        } else {
            I rhs = imul(ipt(4.0), diffRd);
            int B;
            if (ilo(diffR) <= 0.0) return 0;
            for (B = B_min; B <= 200; B++) {
                I bp = ipow_int(ipt((double)B), 3);
                if (ilo(bp) >= ihi(rhs)) {
                    *init_out = -(double)B;
                    return 1;
                }
            }
            return 0;
        }
    } else {
        int pi = ctx->p_num;
        /* Need B^(1/(p-1)) > 2/delta => for delta=4, B >= 2 suffices; for delta=1, need B > 2^(p-1) */
        int B_min = 2;
        if (delta < 2.0) {
            int k, p2 = 1;
            for (k = 0; k < pi - 1; k++) p2 *= 2;
            B_min = p2 + 1;
        }
        if (want_dir == CERT_LT) {
            if (ilo(diffR) <= (double)(pi - 1)) return 0;
            *init_out = -1.0;
            return 1;
        } else {
            I rhs = imul(ipt(2.0), diffRd);
            int B;
            if (ilo(diffR) <= 0.0) return 0;
            for (B = B_min; B <= 200; B++) {
                I bp = imul(ipt((double)(pi - 1)), ipow_int(ipt((double)B), pi));
                if (ilo(bp) >= ihi(rhs)) {
                    *init_out = -(double)B;
                    return 1;
                }
            }
            return 0;
        }
    }
}

static CertDir run_witness(PotKind kind, int p_num, int p_den, double lam, double R,
                           int is_dirichlet, CertDir want_dir) {
    OdeCtx ctx;
    double init_val = 0.0;
    int max_steps = 80000;
    int step;
    int saved_bad;

    ctx.kind = kind;
    ctx.p_num = p_num;
    ctx.p_den = p_den;
    ctx.lam = lam;
    ctx.R = R;

    if (lam <= 0.0) return CERT_UNDECIDED;
    if (!verify_tail_start(&ctx, want_dir, &init_val)) return CERT_UNDECIDED;

    saved_bad = g_bad;

    if (p_den == 2) {
        /* p = 3/2 */
        ChartKind ch = CH_X_G;
        double x_pt = R;
        double g_pt = 0.0, eta_pt = 0.0;
        I g_iv = ipt(init_val), x_iv = ipt(R);

        for (step = 0; step < max_steps; step++) {
            I w_next, w_box;
            double t_next = 0.0;

            if (ch == CH_X_G) {
                double t_lim = (kind == POT_FLAT && x_pt > 1.0) ? 1.0 : 0.0;
                if (x_pt == 0.0) {
                    if (want_dir == CERT_LT && (ihi(g_iv) < 0.0 || is_dirichlet)) {
                        return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    }
                    if (want_dir == CERT_GT && !is_dirichlet && ilo(g_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (!ode_step(CH_X_G, x_pt, -1.0, g_iv, 0.0625, t_lim, &ctx, &t_next, &w_next, &w_box)) {
                    return CERT_UNDECIDED;
                }
                x_pt = t_next;
                g_iv = w_next;

                if (x_pt == 0.0) {
                    if (want_dir == CERT_LT && (ihi(g_iv) < 0.0 || is_dirichlet)) {
                        return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    }
                    if (want_dir == CERT_GT && !is_dirichlet && ilo(g_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (!is_dirichlet && ilo(g_iv) > 0.0) {
                    return (want_dir == CERT_GT && g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                }
                if (ihi(g_iv) > -0.25 && ihi(g_iv) < 0.0 && (kind != POT_FLAT || x_pt > 1.02 || x_pt < 0.98)) {
                    double new_g = 0.0;
                    I new_x = ipt(0.0);
                    if (!transfer_2d_picard(CH_G_X, +1, x_pt, g_iv, &ctx, &new_g, &new_x)) return CERT_UNDECIDED;
                    if (new_g >= 0.0 || new_g <= -0.35) return CERT_UNDECIDED;
                    if (ihi(new_x) < 0.0) return (want_dir == CERT_LT && g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    if (ilo(new_x) <= 0.0) return CERT_UNDECIDED;
                    g_pt = new_g;
                    x_iv = new_x;
                    ch = CH_G_X;
                } else if (is_dirichlet && ilo(g_iv) >= 0.875 && (kind != POT_FLAT || x_pt < 0.95)) {
                    double new_g = 0.0;
                    I new_x = ipt(0.0);
                    if (!transfer_2d_picard(CH_G_X, +1, x_pt, g_iv, &ctx, &new_g, &new_x)) return CERT_UNDECIDED;
                    if (new_g < 0.8 || new_g > 1.05) return CERT_UNDECIDED;
                    if (ihi(new_x) < 0.0) return (want_dir == CERT_LT && g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    if (ilo(new_x) <= 0.0) return CERT_UNDECIDED;
                    g_pt = new_g;
                    x_iv = new_x;
                    ch = CH_G_X;
                }
            } else if (ch == CH_G_X) {
                double target = (!is_dirichlet || g_pt < 0.0) ? 0.0 : ((g_pt < 0.125) ? 0.125 : 1.0);
                if (g_pt == 0.0) {
                    if (!is_dirichlet) {
                        if (want_dir == CERT_LT && ihi(x_iv) < 0.0) {
                            return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                        }
                        if (want_dir == CERT_GT && ilo(x_iv) > 0.0) {
                            return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                        }
                        return CERT_UNDECIDED;
                    }
                    target = 0.125;
                } else if (g_pt == 0.125) {
                    if (ilo(x_iv) > 0.0) {
                        double new_x = 0.0;
                        I new_g = ipt(0.0);
                        if (!transfer_2d_picard(CH_X_G, -1, 0.125, x_iv, &ctx, &new_x, &new_g)) return CERT_UNDECIDED;
                        if (new_x <= 0.0 || ilo(new_g) <= 0.0) return CERT_UNDECIDED;
                        x_pt = new_x;
                        g_iv = new_g;
                        ch = CH_X_G;
                        continue;
                    }
                    return CERT_UNDECIDED;
                } else if (g_pt == 1.0) {
                    if (ilo(x_iv) > 0.0) { ch = CH_ETA_X; eta_pt = 1.0; continue; }
                    return CERT_UNDECIDED;
                }
                if (!ode_step(CH_G_X, g_pt, 1.0, x_iv, 0.015625, target, &ctx, &t_next, &w_next, &w_box)) {
                    return CERT_UNDECIDED;
                }
                g_pt = t_next;
                x_iv = w_next;

                if (ihi(x_iv) < 0.0) {
                    return (want_dir == CERT_LT && g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                }
                if (!is_dirichlet && g_pt == 0.0) {
                    if (want_dir == CERT_GT && ilo(x_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (is_dirichlet && g_pt == 0.125 && ilo(x_iv) > 0.0) {
                    double new_x = 0.0;
                    I new_g = ipt(0.0);
                    if (!transfer_2d_picard(CH_X_G, -1, 0.125, x_iv, &ctx, &new_x, &new_g)) return CERT_UNDECIDED;
                    if (new_x <= 0.0 || ilo(new_g) <= 0.0) return CERT_UNDECIDED;
                    x_pt = new_x;
                    g_iv = new_g;
                    ch = CH_X_G;
                }
                if (is_dirichlet && g_pt == 1.0 && ilo(x_iv) > 0.0) {
                    ch = CH_ETA_X;
                    eta_pt = 1.0;
                }
            } else if (ch == CH_ETA_X) {
                if (eta_pt == 0.0) {
                    if (ilo(x_iv) > 0.0) return (want_dir == CERT_GT && g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                    return CERT_UNDECIDED;
                }
                if (!ode_step(CH_ETA_X, eta_pt, -1.0, x_iv, 0.015625, 0.0, &ctx, &t_next, &w_next, &w_box)) {
                    return CERT_UNDECIDED;
                }
                eta_pt = t_next;
                x_iv = w_next;
                if (ihi(x_iv) < 0.0) {
                    return (want_dir == CERT_LT && g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                }
                if (eta_pt == 0.0 && ilo(x_iv) > 0.0) {
                    return (want_dir == CERT_GT && g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                }
            }
        }
        return CERT_UNDECIDED;
    } else {
        /* Integer p >= 2 */
        ChartKind ch = CH_X_Y_NEG;
        double x_pt = R, y_pt = 0.0;
        I y_iv = ipt(init_val), x_iv = ipt(R), z_iv = ipt(0.0);

        for (step = 0; step < max_steps; step++) {
            I w_next, w_box;
            double t_next = 0.0;

            if (ch == CH_X_Y_NEG) {
                double t_lim = (kind == POT_FLAT && x_pt > 1.0) ? 1.0 : 0.0;
                if (x_pt == 0.0) {
                    if (want_dir == CERT_LT && ihi(y_iv) < 0.0) {
                        return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    }
                    if (want_dir == CERT_GT && !is_dirichlet && ilo(y_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (!ode_step(CH_X_Y_NEG, x_pt, -1.0, y_iv, 0.0625, t_lim, &ctx, &t_next, &w_next, &w_box)) {
                    return CERT_UNDECIDED;
                }
                x_pt = t_next;
                y_iv = w_next;

                if (x_pt == 0.0) {
                    if (want_dir == CERT_LT && ihi(y_iv) < 0.0) {
                        return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    }
                    if (want_dir == CERT_GT && !is_dirichlet && ilo(y_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (!is_dirichlet && ilo(y_iv) > 0.0) {
                    return (want_dir == CERT_GT && g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                }
                if (ihi(y_iv) > -0.375 && (kind != POT_FLAT || x_pt > 1.02 || x_pt < 0.98)) {
                    double new_y = 0.0;
                    I new_x = ipt(0.0);
                    if (!transfer_2d_picard(CH_Y_X, +1, x_pt, y_iv, &ctx, &new_y, &new_x)) return CERT_UNDECIDED;
                    if (new_y >= 0.0 || new_y <= -0.5) return CERT_UNDECIDED;
                    if (ihi(new_x) < 0.0) return (want_dir == CERT_LT && g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    if (ilo(new_x) <= 0.0) return CERT_UNDECIDED;
                    y_pt = new_y;
                    x_iv = new_x;
                    ch = CH_Y_X;
                }
            } else if (ch == CH_Y_X) {
                double target = (!is_dirichlet || y_pt < 0.0) ? 0.0 : 0.375;
                if (y_pt == 0.0) {
                    if (!is_dirichlet) {
                        if (want_dir == CERT_LT && ihi(x_iv) < 0.0) {
                            return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                        }
                        if (want_dir == CERT_GT && ilo(x_iv) > 0.0) {
                            return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                        }
                        return CERT_UNDECIDED;
                    }
                    target = 0.375;
                }
                if (!ode_step(CH_Y_X, y_pt, 1.0, x_iv, 0.015625, target, &ctx, &t_next, &w_next, &w_box)) {
                    return CERT_UNDECIDED;
                }
                y_pt = t_next;
                x_iv = w_next;

                if (ihi(x_iv) < 0.0) {
                    return (want_dir == CERT_LT && g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                }
                if (!is_dirichlet && y_pt == 0.0) {
                    if (want_dir == CERT_GT && ilo(x_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (is_dirichlet && y_pt == 0.375 && ilo(x_iv) > 0.0) {
                    double new_x = 0.0;
                    I new_y = ipt(0.0);
                    if (!transfer_2d_picard(CH_X_Y_POS, -1, 0.375, x_iv, &ctx, &new_x, &new_y)) return CERT_UNDECIDED;
                    if (new_x <= 0.0 || ilo(new_y) <= 0.1) return CERT_UNDECIDED;
                    x_pt = new_x;
                    y_iv = new_y;
                    ch = CH_X_Y_POS;
                }
            } else if (ch == CH_X_Y_POS) {
                double t_lim = (kind == POT_FLAT && x_pt > 1.0) ? 1.0 : 0.0;
                if (x_pt == 0.0) {
                    if (want_dir == CERT_LT && ilo(y_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (!ode_step(CH_X_Y_POS, x_pt, -1.0, y_iv, 0.03125, t_lim, &ctx, &t_next, &w_next, &w_box)) {
                    return CERT_UNDECIDED;
                }
                x_pt = t_next;
                y_iv = w_next;

                if (x_pt == 0.0) {
                    if (want_dir == CERT_LT && ilo(y_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (ilo(y_iv) >= 1.0) {
                    int sbad = 0;
                    z_iv = idiv_safe(ipt(1.0), y_iv, &sbad);
                    if (sbad || !(ilo(z_iv) > 0.0)) return CERT_UNDECIDED;
                    ch = CH_X_Z;
                }
            } else if (ch == CH_X_Z) {
                double t_lim = (kind == POT_FLAT && x_pt > 1.0) ? 1.0 : 0.0;
                if (x_pt == 0.0) {
                    if (want_dir == CERT_LT && ilo(z_iv) > 0.0) {
                        return (g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                    }
                    return CERT_UNDECIDED;
                }
                if (!ode_step(CH_X_Z, x_pt, -1.0, z_iv, 0.015625, t_lim, &ctx, &t_next, &w_next, &w_box)) {
                    return CERT_UNDECIDED;
                }
                x_pt = t_next;
                z_iv = w_next;

                if (ihi(z_iv) < 0.0) {
                    return (want_dir == CERT_GT && g_bad == saved_bad) ? CERT_GT : CERT_UNDECIDED;
                }
                if (x_pt == 0.0 && ilo(z_iv) > 0.0) {
                    return (want_dir == CERT_LT && g_bad == saved_bad) ? CERT_LT : CERT_UNDECIDED;
                }
            }
        }
        return CERT_UNDECIDED;
    }
}

/* Fast non-interval point RK4 heuristic to pre-locate the eigenvalue before
 * authoritative interval certification (zero effect on soundness: final endpoints
 * are always independently verified by run_witness). */
static double dpow_int(double x, int e) {
    double r = 1.0, b = x;
    int k = e;
    while (k > 0) {
        if (k & 1) r *= b;
        k >>= 1;
        if (k > 0) b *= b;
    }
    return r;
}

static double rk4_rhs(ChartKind ch, double t, double t_dir, double w, PotKind kind, int p_num, double lam) {
    if (ch == CH_X_Y_NEG) {
        double V = eval_V_pt(kind, t);
        return -t_dir * ((V - lam) / ((double)(p_num - 1) * dpow_int(-w, p_num - 2)) - w * w);
    } else if (ch == CH_Y_X) {
        double ay = w >= 0.0 ? 0.0 : 0.0; /* unused */
        double yt = t >= 0.0 ? t : -t;
        double V = eval_V_pt(kind, w);
        (void)ay;
        return t_dir * ((double)(p_num - 1) * dpow_int(yt, p_num - 2)) / (V - lam - (double)(p_num - 1) * dpow_int(yt, p_num));
    } else if (ch == CH_X_Y_POS) {
        double V = eval_V_pt(kind, t);
        return -t_dir * ((V - lam) / ((double)(p_num - 1) * dpow_int(w, p_num - 2)) - w * w);
    } else if (ch == CH_X_Z) {
        double V = eval_V_pt(kind, t);
        return -t_dir * (1.0 - (V - lam) * dpow_int(w, p_num) / (double)(p_num - 1));
    } else if (ch == CH_X_G) {
        double V = eval_V_pt(kind, t);
        double g3 = w * w * w;
        return -t_dir * (V - lam - (w >= 0.0 ? 0.5 * g3 : 0.5 * (-g3)));
    } else if (ch == CH_G_X) {
        double V = eval_V_pt(kind, w);
        double g3 = t * t * t;
        return t_dir / (V - lam - (t >= 0.0 ? 0.5 * g3 : 0.5 * (-g3)));
    } else { /* CH_ETA_X */
        double V = eval_V_pt(kind, w);
        double e3 = t * t * t;
        return t_dir * (4.0 * e3) / (1.0 - 2.0 * (V - lam) * e3 * e3);
    }
}

static int rk4_dir_heuristic(PotKind kind, int p_num, int p_den, double lam, double R, int is_dirichlet) {
    /* returns -1 if lam < eig, +1 if lam > eig */
    double x = R;
    int step;
    if (p_den == 2) {
        double g = -1.5, g_pt = 0.0, eta = 0.0;
        ChartKind ch = CH_X_G;
        for (step = 0; step < 60000; step++) {
            if (ch == CH_X_G) {
                double h = dmin(0.005, x);
                if (kind == POT_FLAT && x > 1.0 && x - h < 1.0) h = x - 1.0;
                double k1 = rk4_rhs(CH_X_G, x, 1.0, g, kind, p_num, lam);
                double k2 = rk4_rhs(CH_X_G, x - 0.5*h, 1.0, g + 0.5*h*k1, kind, p_num, lam);
                double k3 = rk4_rhs(CH_X_G, x - 0.5*h, 1.0, g + 0.5*h*k2, kind, p_num, lam);
                double k4 = rk4_rhs(CH_X_G, x - h, 1.0, g + h*k3, kind, p_num, lam);
                g += (h/6.0)*(k1 + 2.0*k2 + 2.0*k3 + k4);
                x -= h;
                if (x <= 0.0) return (g > 0.0 && !is_dirichlet) ? 1 : -1;
                if (!is_dirichlet && g > 0.0) return 1;
                if (g > -0.15 && g < 0.0 && (kind != POT_FLAT || x > 1.02 || x < 0.98)) { g_pt = g; ch = CH_G_X; }
                else if (is_dirichlet && g >= 0.875 && (kind != POT_FLAT || x < 0.95)) { g_pt = g; ch = CH_G_X; }
            } else if (ch == CH_G_X) {
                double tgt = (g_pt < 0.0) ? 0.0 : ((g_pt < 0.5) ? 0.125 : 1.0);
                double h = dmin(0.01, tgt - g_pt);
                double k1 = rk4_rhs(CH_G_X, g_pt, 1.0, x, kind, p_num, lam);
                double k2 = rk4_rhs(CH_G_X, g_pt + 0.5*h, 1.0, x + 0.5*h*k1, kind, p_num, lam);
                double k3 = rk4_rhs(CH_G_X, g_pt + 0.5*h, 1.0, x + 0.5*h*k2, kind, p_num, lam);
                double k4 = rk4_rhs(CH_G_X, g_pt + h, 1.0, x + h*k3, kind, p_num, lam);
                x += (h/6.0)*(k1 + 2.0*k2 + 2.0*k3 + k4);
                g_pt += h;
                if (x <= 0.0) return -1;
                if (!is_dirichlet && g_pt >= 0.0) return 1;
                if (is_dirichlet && tgt == 0.125 && g_pt >= 0.125) { g = g_pt; ch = CH_X_G; }
                if (is_dirichlet && tgt == 1.0 && g_pt >= 1.0) { eta = 1.0; ch = CH_ETA_X; }
            } else {
                double h = dmin(0.01, eta);
                double k1 = rk4_rhs(CH_ETA_X, eta, -1.0, x, kind, p_num, lam);
                double k2 = rk4_rhs(CH_ETA_X, eta - 0.5*h, -1.0, x + 0.5*h*k1, kind, p_num, lam);
                double k3 = rk4_rhs(CH_ETA_X, eta - 0.5*h, -1.0, x + 0.5*h*k2, kind, p_num, lam);
                double k4 = rk4_rhs(CH_ETA_X, eta - h, -1.0, x + h*k3, kind, p_num, lam);
                x += (h/6.0)*(k1 + 2.0*k2 + 2.0*k3 + k4);
                eta -= h;
                if (x <= 0.0) return -1;
                if (eta <= 0.0) return 1;
            }
        }
    } else {
        double y = -1.5, z = 0.0;
        ChartKind ch = CH_X_Y_NEG;
        for (step = 0; step < 60000; step++) {
            if (ch == CH_X_Y_NEG) {
                double h = dmin(0.005, x);
                if (kind == POT_FLAT && x > 1.0 && x - h < 1.0) h = x - 1.0;
                double k1 = rk4_rhs(CH_X_Y_NEG, x, 1.0, y, kind, p_num, lam);
                double k2 = rk4_rhs(CH_X_Y_NEG, x - 0.5*h, 1.0, y + 0.5*h*k1, kind, p_num, lam);
                double k3 = rk4_rhs(CH_X_Y_NEG, x - 0.5*h, 1.0, y + 0.5*h*k2, kind, p_num, lam);
                double k4 = rk4_rhs(CH_X_Y_NEG, x - h, 1.0, y + h*k3, kind, p_num, lam);
                y += (h/6.0)*(k1 + 2.0*k2 + 2.0*k3 + k4);
                x -= h;
                if (x <= 0.0) return (y > 0.0 && !is_dirichlet) ? 1 : -1;
                if (!is_dirichlet && y > 0.0) return 1;
                if (y > -0.375 && (kind != POT_FLAT || x > 1.02 || x < 0.98)) ch = CH_Y_X;
            } else if (ch == CH_Y_X) {
                double tgt = (y < 0.0) ? 0.0 : 0.375;
                double h = dmin(0.01, tgt - y);
                double k1 = rk4_rhs(CH_Y_X, y, 1.0, x, kind, p_num, lam);
                double k2 = rk4_rhs(CH_Y_X, y + 0.5*h, 1.0, x + 0.5*h*k1, kind, p_num, lam);
                double k3 = rk4_rhs(CH_Y_X, y + 0.5*h, 1.0, x + 0.5*h*k2, kind, p_num, lam);
                double k4 = rk4_rhs(CH_Y_X, y + h, 1.0, x + h*k3, kind, p_num, lam);
                x += (h/6.0)*(k1 + 2.0*k2 + 2.0*k3 + k4);
                y += h;
                if (x <= 0.0) return -1;
                if (!is_dirichlet && y >= 0.0) return 1;
                if (is_dirichlet && y >= 0.375) ch = CH_X_Y_POS;
            } else if (ch == CH_X_Y_POS) {
                double h = dmin(0.02, x);
                if (kind == POT_FLAT && x > 1.0 && x - h < 1.0) h = x - 1.0;
                double k1 = rk4_rhs(CH_X_Y_POS, x, 1.0, y, kind, p_num, lam);
                double k2 = rk4_rhs(CH_X_Y_POS, x - 0.5*h, 1.0, y + 0.5*h*k1, kind, p_num, lam);
                double k3 = rk4_rhs(CH_X_Y_POS, x - 0.5*h, 1.0, y + 0.5*h*k2, kind, p_num, lam);
                double k4 = rk4_rhs(CH_X_Y_POS, x - h, 1.0, y + h*k3, kind, p_num, lam);
                y += (h/6.0)*(k1 + 2.0*k2 + 2.0*k3 + k4);
                x -= h;
                if (x <= 0.0) return -1;
                if (y >= 1.0) { z = 1.0 / y; ch = CH_X_Z; }
            } else {
                double h = dmin(0.01, x);
                if (kind == POT_FLAT && x > 1.0 && x - h < 1.0) h = x - 1.0;
                double k1 = rk4_rhs(CH_X_Z, x, 1.0, z, kind, p_num, lam);
                double k2 = rk4_rhs(CH_X_Z, x - 0.5*h, 1.0, z + 0.5*h*k1, kind, p_num, lam);
                double k3 = rk4_rhs(CH_X_Z, x - 0.5*h, 1.0, z + 0.5*h*k2, kind, p_num, lam);
                double k4 = rk4_rhs(CH_X_Z, x - h, 1.0, z + h*k3, kind, p_num, lam);
                z += (h/6.0)*(k1 + 2.0*k2 + 2.0*k3 + k4);
                x -= h;
                if (z <= 0.0) return 1;
                if (x <= 0.0) return -1;
            }
        }
    }
    return 0;
}

static I certify_eigenvalue(PotKind kind, int p_num, int p_den, double R,
                            int is_dirichlet, double lo_init, double hi_init) {
    double lo = lo_init, hi = hi_init;
    int iter;
    CertDir d_lo, d_hi;

    /* Fast RK4 pre-localization under nearest-even rounding, then restore RC=+inf */
    set_round_near();
    {
        double rlo = lo_init, rhi = hi_init;
        for (iter = 0; iter < 42; iter++) {
            double mid = 0.5 * (rlo + rhi);
            int d = rk4_dir_heuristic(kind, p_num, p_den, mid, R, is_dirichlet);
            if (d < 0) rlo = mid;
            else if (d > 0) rhi = mid;
            else break;
        }
        double est = 0.5 * (rlo + rhi);
        double delta = 1e-8;
        if (est - delta > lo_init) lo = est - delta;
        if (est + delta < hi_init) hi = est + delta;
    }
    set_round_up();

    d_lo = run_witness(kind, p_num, p_den, lo, R, is_dirichlet, CERT_LT);
    d_hi = run_witness(kind, p_num, p_den, hi, R, is_dirichlet, CERT_GT);
    if (d_lo != CERT_LT || d_hi != CERT_GT || g_bad) {
        lo = lo_init; hi = hi_init;
        d_lo = run_witness(kind, p_num, p_den, lo, R, is_dirichlet, CERT_LT);
        d_hi = run_witness(kind, p_num, p_den, hi, R, is_dirichlet, CERT_GT);
        if (d_lo != CERT_LT || d_hi != CERT_GT || g_bad) {
            g_bad = 1;
            return iiv(0.0, 1.0);
        }
    }
    for (iter = 0; iter < 8; iter++) {
        double mid;
        CertDir d_mid;
        set_round_near();
        mid = 0.5 * (lo + hi);
        set_round_up();
        if (mid <= lo || mid >= hi) break;
        d_mid = run_witness(kind, p_num, p_den, mid, R, is_dirichlet, CERT_LT);
        if (d_mid == CERT_LT) {
            lo = mid;
        } else {
            d_mid = run_witness(kind, p_num, p_den, mid, R, is_dirichlet, CERT_GT);
            if (d_mid == CERT_GT) {
                hi = mid;
            } else {
                break;
            }
        }
    }
    /* Re-verify final endpoints independently */
    if (run_witness(kind, p_num, p_den, lo, R, is_dirichlet, CERT_LT) != CERT_LT) g_bad = 1;
    if (run_witness(kind, p_num, p_den, hi, R, is_dirichlet, CERT_GT) != CERT_GT) g_bad = 1;
    return iiv(lo, hi);
}

/* ==================== Certified Tables & Sabotage Suite ==================== */

typedef struct {
    int p_num, p_den;
    double R;
    double a_lo, a_hi;
    double b_lo, b_hi;
} ConeSpec;

typedef struct {
    PotKind kind;
    const char *label;
    int p_num, p_den;
    double R;
    double a_lo, a_hi;
    double b_lo, b_hi;
} BenchSpec;

static const ConeSpec CONES[] = {
    { 3, 2, 14.0, 1.257650, 1.257652, 2.345538, 2.345540 },
    { 2, 1, 14.0, 1.018792, 1.018794, 2.338106, 2.338108 },
    { 3, 1, 14.0, 0.688705, 0.688707, 2.196114, 2.196116 },
    { 4, 1, 14.0, 0.498530, 0.498532, 2.051576, 2.051578 },
    { 6, 1, 14.0, 0.305059, 0.305061, 1.836873, 1.836876 },
    { 8, 1, 14.0, 0.212850, 0.212853, 1.695175, 1.695178 },
    {12, 1, 16.0, 0.128046, 0.128049, 1.523508, 1.523511 },
    {16, 1, 19.0, 0.089743, 0.089746, 1.423431, 1.423434 }
};
#define N_CONES ((int)(sizeof(CONES)/sizeof(CONES[0])))

static const BenchSpec BENCHES[] = {
    { POT_QUAD,  "x^2 (harmonic)",       3, 2,  6.5, 1.251167, 1.251170, 2.816600, 2.816602 },
    { POT_QUAD,  "x^2 (harmonic)",       2, 1,  6.5, 0.999999, 1.000001, 2.999999, 3.000001 },
    { POT_QUAD,  "x^2 (harmonic)",       3, 1,  6.5, 0.603505, 0.603508, 2.994123, 2.994126 },
    { POT_QUAD,  "x^2 (harmonic)",       4, 1,  6.5, 0.375074, 0.375077, 2.853673, 2.853676 },
    { POT_QUART, "x^4 (quartic)",        3, 2,  5.0, 1.276512, 1.276515, 3.269889, 3.269892 },
    { POT_QUART, "x^4 (quartic)",        2, 1,  5.0, 1.060361, 1.060364, 3.799672, 3.799675 },
    { POT_QUART, "x^4 (quartic)",        3, 1,  5.0, 0.619067, 0.619070, 4.196605, 4.196608 },
    { POT_QUART, "x^4 (quartic)",        4, 1,  5.0, 0.341990, 0.341994, 4.203329, 4.203332 },
    { POT_FLAT,  "(|x|-1)_+ (flat)",     3, 2, 15.0, 0.603376, 0.603379, 1.456779, 1.456782 },
    { POT_FLAT,  "(|x|-1)_+ (flat)",     2, 1, 15.0, 0.415907, 0.415910, 1.397696, 1.397699 },
    { POT_FLAT,  "(|x|-1)_+ (flat)",     3, 1, 15.0, 0.188521, 0.188524, 1.218257, 1.218260 },
    { POT_FLAT,  "(|x|-1)_+ (flat)",     4, 1, 15.0, 0.086329, 0.086332, 1.062038, 1.062041 }
};
#define N_BENCHES ((int)(sizeof(BENCHES)/sizeof(BENCHES[0])))

static int run_sabotage_suite(void) {
    int fails = 0;
    I C_p15, C_p3;

    printf("=== Sabotage Suite (6 Negative Targets vs Common Positive Control) ===\n");

    /* SAB1: False lower witness for p=2 cone b_2 > 2.338108 (above |a_1|) */
    {
        CertDir d = run_witness(POT_CONE, 2, 1, 2.338108, 20.0, 1, CERT_LT);
        int rejected = (d != CERT_LT);
        printf("SAB1 false lower bound b_2 > 2.338108: dir=%d => %s\n", (int)d, rejected ? "REJECTED [PASS]" : "SAB=UNEXPECTED PASS");
        if (!rejected) fails++;
    }

    /* SAB2: False upper witness for p=2 cone a_2 < 1.018792 (below |a_1'|) */
    {
        CertDir d = run_witness(POT_CONE, 2, 1, 1.018792, 20.0, 0, CERT_GT);
        int rejected = (d != CERT_GT);
        printf("SAB2 false upper bound a_2 < 1.018792: dir=%d => %s\n", (int)d, rejected ? "REJECTED [PASS]" : "SAB=UNEXPECTED PASS");
        if (!rejected) fails++;
    }

    /* SAB3: False upper threshold C_Airy(3/2) <= 1.865010 */
    {
        int sbad = 0;
        I a = certify_eigenvalue(POT_CONE, 3, 2, 20.0, 0, 1.257650, 1.257652);
        I b = certify_eigenvalue(POT_CONE, 3, 2, 20.0, 1, 2.345538, 2.345540);
        C_p15 = idiv_safe(b, a, &sbad);
        int rejected = (!sbad && !g_bad && ilo(C_p15) > 1.865010);
        printf("SAB3 false cone ceiling C(3/2) <= 1.865010: C_lo=%.12f => %s\n", ilo(C_p15), rejected ? "REJECTED [PASS]" : "SAB=UNEXPECTED PASS");
        if (!rejected) fails++;
    }

    /* SAB4: False upper witness for p=16 cone a_16 < 0.089740 */
    {
        CertDir d = run_witness(POT_CONE, 16, 1, 0.089740, 22.0, 0, CERT_GT);
        int rejected = (d != CERT_GT);
        printf("SAB4 false upper bound a_16 < 0.089740: dir=%d => %s\n", (int)d, rejected ? "REJECTED [PASS]" : "SAB=UNEXPECTED PASS");
        if (!rejected) fails++;
    }

    /* SAB5: False harmonic p=3 ratio <= 4.960 (true ~ 4.961217) */
    {
        int sbad = 0;
        I a = certify_eigenvalue(POT_QUAD, 3, 1, 6.0, 0, 0.603505, 0.603508);
        I b = certify_eigenvalue(POT_QUAD, 3, 1, 6.0, 1, 2.994123, 2.994126);
        C_p3 = idiv_safe(b, a, &sbad);
        int rejected = (!sbad && !g_bad && ilo(C_p3) > 4.960);
        printf("SAB5 false harmonic p=3 ratio <= 4.960: R_lo=%.12f => %s\n", ilo(C_p3), rejected ? "REJECTED [PASS]" : "SAB=UNEXPECTED PASS");
        if (!rejected) fails++;
    }

    /* SAB6: Truncated tail R = 1.0 for p=2 cone b_2 (violates V(R) - lam > p - 1) */
    {
        CertDir d = run_witness(POT_CONE, 2, 1, 2.338, 1.0, 1, CERT_LT);
        int rejected = (d == CERT_UNDECIDED);
        printf("SAB6 truncated tail R=1.0 for p=2 b_2: dir=%d => %s\n", (int)d, rejected ? "REJECTED [PASS]" : "SAB=UNEXPECTED PASS");
        if (!rejected) fails++;
    }

    if (fails == 0 && !g_bad) {
        printf("ALL 6/6 SABOTAGE TARGETS CLEANLY REJECTED [PASS]\n");
        return 0;
    }
    printf("SABOTAGE SUITE FAILED (%d failures, g_bad=%d)\n", fails, g_bad);
    return 1;
}

int main(int argc, char **argv) {
    I cone_ratios[N_CONES];
    int i, j;

    set_round_up();
    if (!verify_mxcsr_round_up()) {
        fprintf(stderr, "FATAL: MXCSR round-to-+inf verification failed\n");
        return 1;
    }

    if (argc > 1 && strcmp(argv[1], "--sabotage") == 0) {
        return run_sabotage_suite();
    }

    printf("=== Zero-libm C99 Directed-Rounding p-Laplacian Conical Ratio Certificate ===\n");
    printf("MXCSR verified: RC=+inf, FTZ=0, DAZ=0\n\n");

    printf("--- Section 1: Certified Conical Eigenvalues and Sharp Ratios C_Airy(p) ---\n");
    for (i = 0; i < N_CONES; i++) {
        const ConeSpec *cs = &CONES[i];
        int sbad = 0;
        I a = certify_eigenvalue(POT_CONE, cs->p_num, cs->p_den, cs->R, 0, cs->a_lo, cs->a_hi);
        I b = certify_eigenvalue(POT_CONE, cs->p_num, cs->p_den, cs->R, 1, cs->b_lo, cs->b_hi);
        I r = idiv_safe(b, a, &sbad);
        if (sbad || g_bad || ilo(a) <= 0.0 || ilo(b) <= 0.0 || ilo(r) <= 1.0) {
            fprintf(stderr, "FATAL: certification failed for p=%d/%d (g_bad=%d, sbad=%d)\n",
                    cs->p_num, cs->p_den, g_bad, sbad);
            return 1;
        }
        cone_ratios[i] = r;
        printf("p=%2d/%d: a in [%a, %a] (%.12f, %.12f)\n",
               cs->p_num, cs->p_den, ilo(a), ihi(a), ilo(a), ihi(a));
        printf("        b in [%a, %a] (%.12f, %.12f)\n",
               ilo(b), ihi(b), ilo(b), ihi(b));
        printf("  C_%d_%d in [%a, %a] (%.12f, %.12f)\n",
               cs->p_num, cs->p_den, ilo(r), ihi(r), ilo(r), ihi(r));
    }

    printf("\n--- Section 2: Strict Monotonicity C_Airy(p_{k+1}) > C_Airy(p_k) ---\n");
    for (i = 0; i + 1 < N_CONES; i++) {
        if (!(ihi(cone_ratios[i]) < ilo(cone_ratios[i + 1]))) {
            fprintf(stderr, "FATAL: monotonicity failed at idx %d\n", i);
            return 1;
        }
        printf("  C(%d/%d)_hi = %.12f < C(%d/%d)_lo = %.12f [PASS]\n",
               CONES[i].p_num, CONES[i].p_den, ihi(cone_ratios[i]),
               CONES[i+1].p_num, CONES[i+1].p_den, ilo(cone_ratios[i+1]));
    }

    printf("\n--- Section 3: Non-Conical Convex Well Strict Separations ---\n");
    for (i = 0; i < N_BENCHES; i++) {
        const BenchSpec *bs = &BENCHES[i];
        int sbad = 0, cidx = -1;
        I a = certify_eigenvalue(bs->kind, bs->p_num, bs->p_den, bs->R, 0, bs->a_lo, bs->a_hi);
        I b = certify_eigenvalue(bs->kind, bs->p_num, bs->p_den, bs->R, 1, bs->b_lo, bs->b_hi);
        I r = idiv_safe(b, a, &sbad);
        for (j = 0; j < N_CONES; j++) {
            if (CONES[j].p_num == bs->p_num && CONES[j].p_den == bs->p_den) { cidx = j; break; }
        }
        if (sbad || g_bad || cidx < 0 || !(ihi(cone_ratios[cidx]) < ilo(r))) {
            fprintf(stderr, "FATAL: benchmark failed for %s p=%d/%d\n", bs->label, bs->p_num, bs->p_den);
            return 1;
        }
        printf("  %s p=%d/%d: ratio in [%a, %a] (%.12f, %.12f) > C_hi=%.12f [PASS]\n",
               bs->label, bs->p_num, bs->p_den, ilo(r), ihi(r), ilo(r), ihi(r), ihi(cone_ratios[cidx]));
    }

    if (g_bad) {
        fprintf(stderr, "FATAL: g_bad nonzero at exit\n");
        return 1;
    }
    printf("\nALL CERTIFICATES VERIFIED CLEANLY (g_bad=0) [PASS]\n");
    return 0;
}
