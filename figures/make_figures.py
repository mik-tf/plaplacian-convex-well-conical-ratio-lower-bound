"""Publication-grade vector PDF figures for:
Sharp Conical Lower Bounds and Large-p Asymptotics for the Fundamental
Eigenvalue Ratio of One-Dimensional p-Laplacian Confining Convex Wells.
"""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Latin Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "xtick.labelsize": 10.0,
    "ytick.labelsize": 10.0,
    "legend.fontsize": 8.6,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.8,
})

BLUE = "#0072B2"
VERMILION = "#D55E00"
GREEN = "#009E73"
ORANGE = "#E69F00"
PURPLE = "#CC79A7"
DARK = "#222222"
GRAY = "#777777"

# Reference high-precision values inside C99 enclosures (for plotting)
CERT_CONES = {
    1.5: (1.257651072981, 2.345539127965, 1.865015804746),
    2.0: (1.018792971647, 2.338107410460, 2.294977954823),
    3.0: (0.688705721294, 2.196114824629, 3.188756469891),
    4.0: (0.498530657300, 2.051577482501, 4.115248385348),
    6.0: (0.305060244804, 1.836874586565, 6.021350267205),
    8.0: (0.212851543940, 1.695176270226, 7.964124848935),
    12.0: (0.128047531707, 1.523509782915, 11.898001957591),
    16.0: (0.089744446170, 1.423432538496, 15.860954067287),
}


def solve_cone(p, s0=22.0):
    q = p / (p - 1.0)
    g0 = -((s0 / (p - 1.0)) ** (1.0 / q))
    def ev_g0(s, y): return y[0]
    def ev_g1(s, y): return y[0] - 1.0
    ev_g1.terminal = True
    sol1 = solve_ivp(
        lambda s, y: [s - (p - 1.0) * (abs(y[0]) ** q)],
        (s0, -5.0),
        [g0],
        method="DOP853",
        rtol=1e-12,
        atol=1e-13,
        events=[ev_g0, ev_g1],
    )
    assert sol1.success and len(sol1.t_events[0]) > 0 and len(sol1.t_events[1]) > 0
    a = -float(sol1.t_events[0][0])
    s1 = float(sol1.t_events[1][0])
    def ev_z0(s, y): return y[0]
    ev_z0.terminal = True
    sol2 = solve_ivp(
        lambda s, y: [1.0 - s * ((min(abs(y[0]), 4.0) if y[0] < 0.0 else abs(y[0])) ** p) / (p - 1.0)],
        (s1, -20.0),
        [1.0],
        method="DOP853",
        rtol=1e-12,
        atol=1e-13,
        events=[ev_z0],
    )
    assert sol2.success and len(sol2.t_events[0]) > 0
    b = -float(sol2.t_events[0][0])
    return a, b, b / a


def solve_pot(p, Vfn, R, lam_lo, lam_hi, is_dirichlet):
    q = p / (p - 1.0)

    def shoot(lam):
        g0 = -((max(Vfn(R) - lam, 0.1) / (p - 1.0)) ** (1.0 / q))
        def ev_g1(x, y): return y[0] - 1.0
        ev_g1.terminal = True
        sol1 = solve_ivp(
            lambda x, y: [Vfn(x) - lam - (p - 1.0) * (abs(y[0]) ** q)],
            (R, 0.0),
            [g0],
            method="DOP853",
            rtol=1e-10,
            atol=1e-11,
            events=[ev_g1],
        )
        assert sol1.success
        if len(sol1.t_events[0]) == 0:
            return float(sol1.y[0][-1]) if not is_dirichlet else -10.0 + float(sol1.y[0][-1])
        if not is_dirichlet:
            return +10.0
        x1 = float(sol1.t_events[0][0])
        def ev_z0(x, y): return y[0]
        ev_z0.terminal = True
        sol2 = solve_ivp(
            lambda x, y: [1.0 - (Vfn(x) - lam) * (abs(y[0]) ** p) / (p - 1.0)],
            (x1, 0.0),
            [1.0],
            method="DOP853",
            rtol=1e-10,
            atol=1e-11,
            events=[ev_z0],
        )
        assert sol2.success
        if len(sol2.t_events[0]) > 0:
            return +float(sol2.t_events[0][0])
        return -float(sol2.y[0][-1])

    # Bracket scan if needed
    s_lo, s_hi = shoot(lam_lo), shoot(lam_hi)
    if s_lo * s_hi > 0:
        grid = np.linspace(lam_lo, lam_hi, 16)
        vals = [shoot(g) for g in grid]
        for i in range(len(grid) - 1):
            if vals[i] < 0 and vals[i + 1] >= 0:
                lam_lo, lam_hi = grid[i], grid[i + 1]
                s_lo, s_hi = vals[i], vals[i + 1]
                break
    assert s_lo < 0.0 and s_hi >= 0.0, f"Unbracketed solve_pot: {s_lo}, {s_hi}"
    lo, hi = lam_lo, lam_hi
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        if shoot(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def make_fig1(out_path):
    p_cert = sorted(CERT_CONES.keys())
    c_cert = [CERT_CONES[p][2] for p in p_cert]

    # Dense curve for cone
    p_grid = [1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0]
    c_grid = [CERT_CONES[p][2] if p in CERT_CONES else solve_cone(p)[2] for p in p_grid]

    # Benchmark values at p in {1.5, 2.0, 3.0, 4.0}
    p_b = [1.5, 2.0, 3.0, 4.0]
    r_quad = [2.251176294372, 3.0, 4.961217065324, 7.608264069492]
    r_quart = [2.561578909500, 3.583373136309, 6.778908674579, 12.290732435009]
    r_flat = [2.414377243387, 3.360585114462, 6.462134324931, 12.302080863965]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), dpi=300)
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.97, top=0.88, bottom=0.14)

    # Panel (a)
    ax1.fill_between(p_grid, 0.5, c_grid, color=VERMILION, alpha=0.09, label=r"Forbidden ($\lambda_2^{(p)}/\lambda_1^{(p)} < C_{\mathrm{Airy}}(p)$)")
    ax1.plot(p_grid, c_grid, "-", color=BLUE, linewidth=2.0, zorder=3)
    ax1.plot(p_cert, c_cert, "o", color=BLUE, markersize=5.2, zorder=4, label=r"Certified cone $C_{\mathrm{Airy}}(p)$ ($V = c|x|$)")
    ax1.plot(p_b, r_quad, "s--", color=GREEN, markersize=5.0, linewidth=1.4, zorder=3, label=r"Harmonic $V = x^2$")
    ax1.plot(p_b, r_quart, "^:", color=ORANGE, markersize=5.6, linewidth=1.4, zorder=3, label=r"Quartic $V = x^4$")
    ax1.plot(p_b, r_flat, "D-.", color=PURPLE, markersize=4.6, linewidth=1.3, zorder=3, label=r"Flat-bottom $(|x|-1)_+$")
    p_line = np.linspace(1.1, 16.2, 100)
    ax1.plot(p_line, p_line, ":", color=GRAY, linewidth=1.1, label=r"Leading comparison $y = p$")

    ax1.annotate(
        r"$p=2$: $|a_1|/|a_1'| \approx 2.2950$",
        xy=(2.0, CERT_CONES[2.0][2]),
        xytext=(2.5, 0.92),
        fontsize=9.0,
        color=BLUE,
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.0),
    )
    ax1.set_xlim(1.0, 16.4)
    ax1.set_ylim(0.5, 16.8)
    ax1.set_xlabel(r"Exponent $p$")
    ax1.set_ylabel(r"Fundamental eigenvalue ratio $\lambda_2^{(p)} / \lambda_1^{(p)}$")
    ax1.set_title(r"(a) Sharp conical floor and convex benchmarks")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=8.0)

    # Panel (b): Large-p asymptotic law
    ps_asym = [1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 32.0, 64.0, 128.0, 256.0]
    pa_vals, b_vals, cp_vals = [], [], []
    for p in ps_asym:
        if p in CERT_CONES:
            a, b, r = CERT_CONES[p]
        else:
            a, b, r = solve_cone(p)
        pa_vals.append(p * a)
        b_vals.append(b)
        cp_vals.append(r / p)

    ax2.semilogx(ps_asym, b_vals, "s--", color=VERMILION, markersize=4.8, linewidth=1.7, label=r"$\lambda_2^{(p)}(|x|) \to 1$")
    ax2.semilogx(ps_asym, pa_vals, "o-", color=BLUE, markersize=5.0, linewidth=1.8, label=r"$p\,\lambda_1^{(p)}(|x|) \to 1$")
    ax2.semilogx(ps_asym, cp_vals, "^-.", color=GREEN, markersize=5.0, linewidth=1.6, label=r"$C_{\mathrm{Airy}}(p)/p \to 1$")
    ax2.axhline(1.0, color=DARK, linestyle=":", linewidth=1.2, label=r"Exact limit $1$")

    ax2.annotate(
        rf"$p=256$: $p\lambda_1 \approx {pa_vals[-1]:.3f}$, $\lambda_2 \approx {b_vals[-1]:.3f}$",
        xy=(256, pa_vals[-1]),
        xytext=(24, 1.38),
        fontsize=8.6,
        color=DARK,
        arrowprops=dict(arrowstyle="->", color=DARK, lw=0.9),
    )
    ax2.set_xlim(1.3, 320.0)
    ax2.set_ylim(0.85, 2.48)
    ax2.set_xlabel(r"Exponent $p$ (log scale)")
    ax2.set_ylabel("Scaled eigenvalue / ratio quantity")
    ax2.set_title(r"(b) Large-$p$ asymptotic law")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.3)

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def shoot_profile_p(p, Vfn, lam, R, is_dirichlet):
    """Compute normalized positive half-line eigenfunction u(x) on [0, R]."""
    q = p / (p - 1.0)
    g0 = -((max(Vfn(R) - lam, 0.1) / (p - 1.0)) ** (1.0 / q))
    x_eval = np.linspace(R, 0.0, 600)
    def ev_g1(x, y): return y[0] - 1.0
    ev_g1.terminal = bool(is_dirichlet)
    sol1 = solve_ivp(
        lambda x, y: [Vfn(x) - lam - (p - 1.0) * (abs(y[0]) ** q)],
        (R, 0.0),
        [g0],
        method="DOP853",
        rtol=1e-11,
        atol=1e-12,
        dense_output=True,
        events=[ev_g1],
    )
    assert sol1.success
    xs = np.linspace(0.0, 4.5, 450)
    if not is_dirichlet:
        # g(x) = |u'/u|^(p-2)(u'/u), so u'/u = sgn(g)|g|^(1/(p-1))
        g_vals = sol1.sol(xs)[0]
        yp = np.sign(g_vals) * (np.abs(g_vals) ** (1.0 / (p - 1.0)))
        log_u = np.zeros_like(xs)
        for i in range(1, len(xs)):
            log_u[i] = log_u[i - 1] + 0.5 * (yp[i - 1] + yp[i]) * (xs[i] - xs[i - 1])
        u = np.exp(log_u)
    else:
        assert len(sol1.t_events[0]) > 0
        x1 = float(sol1.t_events[0][0])
        u = np.zeros_like(xs)
        def rhs_uw(x, y):
            uv, wv = y
            return [np.sign(wv) * (abs(wv) ** (q - 1.0)), (Vfn(x) - lam) * np.sign(uv) * (abs(uv) ** (p - 1.0))]
        sol_uw = solve_ivp(rhs_uw, (0.0, min(x1, 4.5)), [0.0, 1.0], method="DOP853", rtol=1e-11, atol=1e-12, dense_output=True)
        assert sol_uw.success
        for i, xv in enumerate(xs):
            if xv <= x1:
                u[i] = max(0.0, float(sol_uw.sol(xv)[0]))
            else:
                # continue by g
                pass
        if x1 < 4.5:
            idx1 = np.searchsorted(xs, x1)
            u_at_x1 = max(1e-12, float(sol_uw.sol(x1)[0]))
            # integrate log u from x1 using g
            xs_tail = xs[idx1:]
            g_tail = sol1.sol(xs_tail)[0]
            yp_tail = np.sign(g_tail) * (np.abs(g_tail) ** (1.0 / (p - 1.0)))
            g_x1 = float(sol1.sol(x1)[0])
            yp_x1 = np.sign(g_x1) * (abs(g_x1) ** (1.0 / (p - 1.0)))
            log_u = np.log(u_at_x1)
            if len(xs_tail) > 0:
                log_u_arr = np.zeros(len(xs_tail))
                log_u_arr[0] = log_u + 0.5 * (yp_x1 + yp_tail[0]) * (xs_tail[0] - x1)
                for j in range(1, len(xs_tail)):
                    log_u_arr[j] = log_u_arr[j - 1] + 0.5 * (yp_tail[j - 1] + yp_tail[j]) * (xs_tail[j] - xs_tail[j - 1])
                u[idx1:] = np.exp(log_u_arr)
    norm = np.trapz(u ** p, xs)
    u = u / (norm ** (1.0 / p))
    return xs, u


def make_fig2(out_path):
    p = 3.0
    c3 = CERT_CONES[3.0][2]
    ts = [0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0]

    def get_curve(Vbase, R):
        ratios = []
        for t in ts:
            Vt = lambda x, t=t, Vb=Vbase: Vb(x) + t * x
            t34 = t ** 0.75
            a_t = solve_pot(p, Vt, R, max(0.05, 0.5 * t34), 2.5 + 1.5 * t34, False)
            b_t = solve_pot(p, Vt, R, max(a_t + 0.05, 1.5 * t34), 5.5 + 3.5 * t34, True)
            ratios.append(b_t / a_t)
        return ratios

    r_quad = get_curve(lambda x: x * x, 7.0)
    r_quart = get_curve(lambda x: x ** 4, 5.0)
    r_flat = get_curve(lambda x: max(0.0, x - 1.0), 20.0)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), dpi=300)
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.97, top=0.88, bottom=0.14)

    # Panel (a)
    ax1.plot(ts, r_quart, "^:", color=ORANGE, markersize=5.2, linewidth=1.6, label=r"$V(x) = x^4$")
    ax1.plot(ts, r_flat, "D-.", color=PURPLE, markersize=4.6, linewidth=1.5, label=r"$V(x) = (|x|-1)_+$")
    ax1.plot(ts, r_quad, "s--", color=GREEN, markersize=4.8, linewidth=1.6, label=r"$V(x) = x^2$")
    ax1.axhline(c3, color=BLUE, linestyle="-", linewidth=1.8, label=rf"Cone limit $C_{{\mathrm{{Airy}}}}(3) \approx {c3:.4f}$")
    ax1.set_xlim(-0.5, 33.0)
    ax1.set_ylim(2.9, 7.1)
    ax1.set_xlabel(r"Homotopy parameter $t$ in $U_t(x) = V(x) + t|x|$")
    ax1.set_ylabel(r"Eigenvalue ratio $b_t / a_t$ ($p = 3$)")
    ax1.set_title(r"(a) Strict homotopy descent along $U_t = V + t|x|$ ($p = 3$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.4)

    # Panel (b): Normalized crossing F_0(x) and virial integrand x(H_0 - h_0) F_0(x) for V=x^2, p=3
    a0 = 0.603506109349
    b0 = 2.994124808728
    xs, u = shoot_profile_p(p, lambda x: x * x, a0, 7.0, False)
    _, v = shoot_profile_p(p, lambda x: x * x, b0, 7.0, True)
    F0 = (v ** p) / b0 - (u ** p) / a0
    # Find crossing s0 where F0 changes from - to +
    idx_cross = np.where((F0[:-1] <= 0) & (F0[1:] > 0) & (xs[:-1] > 0.2))[0][0]
    x_l, x_r, f_l, f_r = xs[idx_cross], xs[idx_cross + 1], F0[idx_cross], F0[idx_cross + 1]
    s0 = float(x_l - f_l * (x_r - x_l) / (f_r - f_l))
    # H_0(x) = V(x)/x + V'(x)/p = x + 2x/3 = (5/3)*x for V=x^2, p=3
    H0 = (1.0 + 2.0 / p) * xs
    h0 = (1.0 + 2.0 / p) * s0
    ker = xs * (H0 - h0) * F0

    ax2.axhline(0.0, color=GRAY, linestyle=":", linewidth=1.0)
    ax2.axvline(s0, color=DARK, linestyle="--", linewidth=1.0, label=rf"Unique crossing $s_0 \approx {s0:.3f}$")
    ax2.plot(xs, F0, "-", color=BLUE, linewidth=1.8, label=r"$F_0(x) = v_0^3/b_0 - u_0^3/a_0$")
    ax2.plot(xs, ker, "-", color=VERMILION, linewidth=1.8, label=r"$x(H_0(x)-h_0)F_0(x) \geq 0$")
    ax2.fill_between(xs, 0.0, ker, color=VERMILION, alpha=0.14)
    ax2.set_xlim(0.0, 2.8)
    ax2.set_ylim(-2.75, 1.00)
    ax2.set_xlabel(r"Position $x$")
    ax2.set_ylabel("Density / virial integrand")
    ax2.set_title(r"(b) Single-crossing virial positivity ($V = x^2$, $p = 3$)")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=8.3)
    print(f"Figure 2(b) crossing s0 = {s0:.6f}")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_intro_fig(out_path):
    x = np.linspace(-2.1, 2.1, 400)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.97, top=0.88, bottom=0.14)

    ax1.plot(x, np.abs(x), "-", color=BLUE, linewidth=2.0, label=r"Cone $|x|$ ($p=3$ ratio $3.1888$)")
    ax1.plot(x, x ** 2, "--", color=GREEN, linewidth=1.6, label=r"Harmonic $x^2$ ($p=3$ ratio $4.9612$)")
    ax1.plot(x, x ** 4, ":", color=ORANGE, linewidth=1.8, label=r"Quartic $x^4$ ($p=3$ ratio $6.7789$)")
    ax1.plot(x, np.maximum(0.0, np.abs(x) - 1.0), "-.", color=PURPLE, linewidth=1.5, label=r"Flat-bottom $(|x|-1)_+$ ($p=3$ ratio $6.4621$)")
    ax1.set_xlim(-2.1, 2.1)
    ax1.set_ylim(-0.1, 3.6)
    ax1.set_xlabel(r"Position $x$")
    ax1.set_ylabel(r"Potential $V(x)$")
    ax1.set_title(r"(a) Representative 1D symmetric convex wells")
    ax1.legend(loc="upper center", frameon=True, framealpha=0.94, fontsize=8.0)

    p_cert = sorted(CERT_CONES.keys())
    c_cert = [CERT_CONES[p][2] for p in p_cert]
    p_line = np.linspace(1.4, 16.2, 100)
    ax2.fill_between(p_cert, 1.0, c_cert, color=VERMILION, alpha=0.09, label=r"Forbidden (no even convex well below $C_{\mathrm{Airy}}(p)$)")
    ax2.plot(p_cert, c_cert, "o-", color=BLUE, markersize=5.2, linewidth=2.0, label=r"Sharp conical floor $C_{\mathrm{Airy}}(p)$")
    ax2.plot(p_line, p_line, ":", color=GRAY, linewidth=1.2, label=r"Leading comparison $y = p$")
    ax2.set_xlim(1.2, 16.4)
    ax2.set_ylim(1.0, 16.6)
    ax2.set_xlabel(r"Exponent $p$")
    ax2.set_ylabel(r"Minimum ratio $\lambda_2^{(p)} / \lambda_1^{(p)}$")
    ax2.set_title(r"(b) Universal conical lower bound across $p$")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=8.2)

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main():
    root = Path(__file__).resolve().parent.parent
    make_fig1(root / "figures" / "fig1_plaplacian_conical_ratio.pdf")
    make_fig2(root / "figures" / "fig2_homotopy_and_largep.pdf")
    make_intro_fig(root / "intro" / "figures" / "fig1_plaplacian_overview.pdf")
    print("Generated all 3 vector PDF figures.")


if __name__ == "__main__":
    main()
