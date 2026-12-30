"""Independent high-precision mpmath + SciPy + SymPy cross-check for:
  "Sharp Conical Lower Bounds and Large-p Asymptotics for the Fundamental
   Eigenvalue Ratio of One-Dimensional p-Laplacian Confining Convex Wells"

Note: The zero-libm directed-rounding C99 interval solver (code/cert_plaplacian_cone.c)
is the authoritative certificate. This script provides an independent floating-point
numerical cross-check (testing a, b, and b/a individually with bracket sign checks,
solver status checks, and cutoff R and tolerance stability checks), 50-digit Airy
zero verification at p=2, B1 regression check at p=3/2, large-p numerical survey
up to p=256, and SymPy algebraic identity checks.
"""
from fractions import Fraction
from pathlib import Path
import re
import mpmath as mp
from scipy.integrate import solve_ivp
import sympy as sp

mp.mp.dps = 50


def parse_c99_receipt(cert_path: Path):
    txt = cert_path.read_text(encoding="utf-8")
    cones = {}
    pat_c = re.compile(
        r"C_(\d+)_(\d+)\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\]"
    )
    for m in pat_c.finditer(txt):
        key = (int(m.group(1)), int(m.group(2)))
        assert key not in cones, f"Duplicate cone ratio key {key}"
        cones[key] = (
            Fraction(float.fromhex(m.group(3))),
            Fraction(float.fromhex(m.group(4))),
        )

    cone_ab = {}
    pat_ab = re.compile(
        r"p=\s*(\d+)/(\d+):\s+a\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\].*?\n"
        r"\s+b\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\]",
        re.M,
    )
    for m in pat_ab.finditer(txt):
        key = (int(m.group(1)), int(m.group(2)))
        assert key not in cone_ab, f"Duplicate cone (a,b) key {key}"
        cone_ab[key] = (
            (Fraction(float.fromhex(m.group(3))), Fraction(float.fromhex(m.group(4)))),
            (Fraction(float.fromhex(m.group(5))), Fraction(float.fromhex(m.group(6)))),
        )

    benches = {}
    pat_b = re.compile(
        r"^\s*(x\^2 \(harmonic\)|x\^4 \(quartic\)|\(\|x\|-1\)_\+ \(flat\))\s+p=(\d+)/(\d+):\s+"
        r"ratio\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\]",
        re.M,
    )
    for m in pat_b.finditer(txt):
        key = (m.group(1), int(m.group(2)), int(m.group(3)))
        assert key not in benches, f"Duplicate bench key {key}"
        benches[key] = (
            Fraction(float.fromhex(m.group(4))),
            Fraction(float.fromhex(m.group(5))),
        )
    return cones, cone_ab, benches


def solve_cone_dop853(p: float, s0: float = 35.0, rtol: float = 1e-13):
    q = p / (p - 1.0)
    g0 = -((s0 / (p - 1.0)) ** (1.0 / q))

    def rhs_g(s, y):
        return [s - (p - 1.0) * (abs(y[0]) ** q)]

    def ev_g0(s, y):
        return y[0]
    ev_g0.terminal = False

    def ev_g1(s, y):
        return y[0] - 1.0
    ev_g1.terminal = True

    sol1 = solve_ivp(
        rhs_g, (s0, -5.0), [g0], method="DOP853", rtol=rtol, atol=1e-15,
        events=[ev_g0, ev_g1],
    )
    assert sol1.success, f"solve_ivp cone g-phase failed: {sol1.message}"
    assert len(sol1.t_events[0]) >= 1 and len(sol1.t_events[1]) >= 1
    a = -float(sol1.t_events[0][0])
    s1 = float(sol1.t_events[1][0])

    def rhs_z(s, y):
        z = min(abs(y[0]), 4.0) if y[0] < 0.0 else abs(y[0])
        return [1.0 - s * (z ** p) / (p - 1.0)]

    def ev_z0(s, y):
        return y[0]
    ev_z0.terminal = True

    sol2 = solve_ivp(
        rhs_z, (s1, -20.0), [1.0], method="DOP853", rtol=rtol, atol=1e-15,
        events=[ev_z0],
    )
    assert sol2.success, f"solve_ivp cone z-phase failed: {sol2.message}"
    assert len(sol2.t_events[0]) >= 1
    b = -float(sol2.t_events[0][0])
    return a, b, b / a


def solve_pot_dop853(
    p: float, Vfn, R: float, lam_lo: float, lam_hi: float,
    is_dirichlet: bool, rtol: float = 2e-13, split_x: float = None,
):
    q = p / (p - 1.0)

    def shoot(lam):
        g0 = -((max(Vfn(R) - lam, 0.1) / (p - 1.0)) ** (1.0 / q))

        def rhs_g(x, y):
            return [Vfn(x) - lam - (p - 1.0) * (abs(y[0]) ** q)]

        def ev_g1(x, y):
            return y[0] - 1.0
        ev_g1.terminal = True

        def ev_z0(x, y):
            return y[0]
        ev_z0.terminal = True

        def rhs_z(x, y):
            return [1.0 - (Vfn(x) - lam) * (abs(y[0]) ** p) / (p - 1.0)]

        if split_x is not None and R > split_x > 0.0:
            s1 = solve_ivp(rhs_g, (R, split_x), [g0], method="DOP853", rtol=rtol, atol=1e-14, events=[ev_g1])
            assert s1.success, f"solve_ivp split outer g failed: {s1.message}"
            if len(s1.t_events[0]) > 0:
                if not is_dirichlet:
                    return +10.0
                x1 = float(s1.t_events[0][0])
                sz1 = solve_ivp(rhs_z, (x1, split_x), [1.0], method="DOP853", rtol=rtol, atol=1e-14, events=[ev_z0])
                assert sz1.success, f"solve_ivp split outer z failed: {sz1.message}"
                if len(sz1.t_events[0]) > 0:
                    return +float(sz1.t_events[0][0])
                z_mid = float(sz1.y[0][-1])
                sz0 = solve_ivp(rhs_z, (split_x, 0.0), [z_mid], method="DOP853", rtol=rtol, atol=1e-14, events=[ev_z0])
                assert sz0.success, f"solve_ivp split inner z failed: {sz0.message}"
                if len(sz0.t_events[0]) > 0:
                    return +float(sz0.t_events[0][0])
                return -float(sz0.y[0][-1])
            g_mid = float(s1.y[0][-1])
            sol1 = solve_ivp(rhs_g, (split_x, 0.0), [g_mid], method="DOP853", rtol=rtol, atol=1e-14, events=[ev_g1])
            assert sol1.success, f"solve_ivp split inner g failed: {sol1.message}"
        else:
            sol1 = solve_ivp(rhs_g, (R, 0.0), [g0], method="DOP853", rtol=rtol, atol=1e-14, events=[ev_g1])
            assert sol1.success, f"solve_ivp g failed: {sol1.message}"

        if len(sol1.t_events[0]) == 0:
            return float(sol1.y[0][-1]) if not is_dirichlet else -10.0 + float(sol1.y[0][-1])
        if not is_dirichlet:
            return +10.0
        x1 = float(sol1.t_events[0][0])

        sol2 = solve_ivp(rhs_z, (x1, 0.0), [1.0], method="DOP853", rtol=rtol, atol=1e-14, events=[ev_z0])
        assert sol2.success, f"solve_ivp z failed: {sol2.message}"
        if len(sol2.t_events[0]) > 0:
            return +float(sol2.t_events[0][0])
        return -float(sol2.y[0][-1])

    s_lo = shoot(lam_lo)
    s_hi = shoot(lam_hi)
    assert s_lo < 0.0 and s_hi > 0.0, f"Invalid sign bracket [{lam_lo}, {lam_hi}]: ({s_lo}, {s_hi})"

    lo, hi = lam_lo, lam_hi
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        if shoot(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def mpf_between_fractions(val: mp.mpf, lo: Fraction, hi: Fraction) -> bool:
    lo_mp = mp.mpf(lo.numerator) / mp.mpf(lo.denominator)
    hi_mp = mp.mpf(hi.numerator) / mp.mpf(hi.denominator)
    return lo_mp <= val <= hi_mp


def check_sympy_identities():
    p, K, IU, IxUp, lam, L, c, x = sp.symbols("p K IU IxUp lam L c x", positive=True)
    expr_vir = sp.simplify(((p - 1) * K - (IU + IxUp - lam)).subs(K, lam - IU))
    assert sp.simplify(expr_vir + p * (IU + IxUp / p - lam)) == 0
    ramp_LHS = (L ** (1 - p)) / (L / (p + 1)) + (L ** 2 / ((p + 1) * (p + 2))) / (L / (p + 1))
    ramp_RHS = (p + 1) / (L ** p) + L / (p + 2)
    assert sp.simplify(ramp_LHS - ramp_RHS) == 0
    tent_LHS = (2 * L ** (1 - p)) / (2 * L / (p + 1)) + (2 * L ** 2 / (p + 1)) / (2 * L / (p + 1))
    tent_RHS = (p + 1) / (L ** p) + L
    assert sp.simplify(tent_LHS - tent_RHS) == 0
    assert sp.simplify((c * x) / x + c / p - (1 + 1 / p) * c) == 0
    print("SymPy algebraic identity checks: 4/4 PASS")


def main():
    root = Path(__file__).resolve().parent.parent
    cert_path = root / "results" / "cert_plaplacian_cone.txt"
    cones, cone_ab, benches = parse_c99_receipt(cert_path)

    print("=== Independent Numerical Cross-Check (mpmath + DOP853 + SymPy) ===")
    print("Authoritative certificate: results/cert_plaplacian_cone.txt (C99 directed-rounding).")
    print("")

    # 50-digit Airy zero check at p = 2 (full 50-digit mpmath comparison, no float cast)
    a1p = abs(mp.findroot(lambda z: mp.diff(mp.airyai, z), mp.mpf("-1.0188")))
    a1 = abs(mp.airyaizero(1))
    c2_exact = a1 / a1p
    print("50-digit Airy zeros (p=2):")
    print(f"  |a_1'| = {mp.nstr(a1p, 35)}")
    print(f"  |a_1|  = {mp.nstr(a1, 35)}")
    print(f"  C_Airy(2) = |a_1|/|a_1'| = {mp.nstr(c2_exact, 35)}")
    a2_box, b2_box = cone_ab[(2, 1)]
    c2_box = cones[(2, 1)]
    assert mpf_between_fractions(a1p, a2_box[0], a2_box[1]), "p=2 |a_1'| outside C99 hex box!"
    assert mpf_between_fractions(a1, b2_box[0], b2_box[1]), "p=2 |a_1| outside C99 hex box!"
    assert mpf_between_fractions(c2_exact, c2_box[0], c2_box[1]), "p=2 C_Airy(2) outside C99 hex box!"
    print("  Airy p=2 exact a, b, and C_Airy(2) lie inside C99 hex boxes (50-digit check): PASS")
    print("")

    # Explicit B1 regression check at p = 3/2: 1.257651072981 < a_(3/2) < 1.257651072982
    a32_box, _ = cone_ab[(3, 2)]
    assert a32_box[0] <= Fraction("1.257651072981") and a32_box[1] >= Fraction("1.257651072982"), (
        "B1 regression: C99 box does not contain both exact endpoints of (1.257651072981, 1.257651072982)"
    )
    a32_d, b32_d, _ = solve_cone_dop853(1.5, s0=35.0, rtol=1e-13)
    assert 1.257651072981 < a32_d < 1.257651072982
    assert a32_box[0] <= Fraction(a32_d) <= a32_box[1], "B1 regression: p=3/2 a outside C99 hex box!"
    print(f"B1 regression check (p=3/2): a={a32_d:.15f} in (1.257651072981, 1.257651072982), C99 box encloses both endpoints: PASS")
    print("")

    print("--- Cross-Check 1: Conical Eigenvalues (a, b, C) and Stability (s0=35 vs 45, rtol=1e-13 vs 1e-11) ---")
    cone_specs = [(3, 2), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (12, 1), (16, 1)]
    for pnum, pden in cone_specs:
        p = pnum / pden
        a1_d, b1_d, r1_d = solve_cone_dop853(p, s0=35.0, rtol=1e-13)
        a2_d, b2_d, r2_d = solve_cone_dop853(p, s0=45.0, rtol=1e-13)
        a3_d, b3_d, r3_d = solve_cone_dop853(p, s0=35.0, rtol=1e-11)
        stab_R = max(abs(a2_d - a1_d), abs(b2_d - b1_d), abs(r2_d - r1_d))
        stab_tol = max(abs(a3_d - a1_d), abs(b3_d - b1_d), abs(r3_d - r1_d))
        (a_lo, a_hi), (b_lo, b_hi) = cone_ab[(pnum, pden)]
        r_lo, r_hi = cones[(pnum, pden)]
        in_a = (a_lo <= Fraction(a1_d) <= a_hi)
        in_b = (b_lo <= Fraction(b1_d) <= b_hi)
        in_r = (r_lo <= Fraction(r1_d) <= r_hi)
        assert in_a and in_b and in_r, f"p={pnum}/{pden}: (a,b,r) outside C99 hex boxes: {(in_a, in_b, in_r)}"
        assert stab_R < 1e-10 and stab_tol < 1e-10
        print(
            f"  p={pnum:2d}/{pden}: a={a1_d:.12f}, b={b1_d:.12f}, C={r1_d:.12f} | "
            f"max_dR={stab_R:.2e}, max_dtol={stab_tol:.2e} | in_C99_hex=(a:{in_a},b:{in_b},C:{in_r})"
        )

    print("")
    print("--- Cross-Check 2: Non-Conical Convex Well Benchmarks (with R and rtol stability) ---")
    bench_defs = [
        ("x^2 (harmonic)", lambda x: x * x, 7.0, 9.0, 3, 2, 1.251167, 1.251170, 2.816600, 2.816602),
        ("x^2 (harmonic)", lambda x: x * x, 7.0, 9.0, 2, 1, 0.999999, 1.000001, 2.999999, 3.000001),
        ("x^2 (harmonic)", lambda x: x * x, 7.0, 9.0, 3, 1, 0.603505, 0.603508, 2.994123, 2.994126),
        ("x^2 (harmonic)", lambda x: x * x, 7.0, 9.0, 4, 1, 0.375074, 0.375077, 2.853673, 2.853676),
        ("x^4 (quartic)", lambda x: x ** 4, 5.0, 6.5, 3, 2, 1.276512, 1.276515, 3.269889, 3.269892),
        ("x^4 (quartic)", lambda x: x ** 4, 5.0, 6.5, 2, 1, 1.060361, 1.060364, 3.799672, 3.799675),
        ("x^4 (quartic)", lambda x: x ** 4, 5.0, 6.5, 3, 1, 0.619067, 0.619070, 4.196605, 4.196608),
        ("x^4 (quartic)", lambda x: x ** 4, 5.0, 6.5, 4, 1, 0.341990, 0.341994, 4.203329, 4.203332),
        ("(|x|-1)_+ (flat)", lambda x: max(0.0, x - 1.0), 20.0, 28.0, 3, 2, 0.603376, 0.603379, 1.456779, 1.456782),
        ("(|x|-1)_+ (flat)", lambda x: max(0.0, x - 1.0), 20.0, 28.0, 2, 1, 0.415907, 0.415910, 1.397696, 1.397699),
        ("(|x|-1)_+ (flat)", lambda x: max(0.0, x - 1.0), 20.0, 28.0, 3, 1, 0.188521, 0.188524, 1.218257, 1.218260),
        ("(|x|-1)_+ (flat)", lambda x: max(0.0, x - 1.0), 20.0, 28.0, 4, 1, 0.086329, 0.086332, 1.062038, 1.062041),
    ]
    for label, Vfn, R1, R2, pnum, pden, alo, ahi, blo, bhi in bench_defs:
        p = pnum / pden
        sx = 1.0 if "flat" in label else None
        a_d = solve_pot_dop853(p, Vfn, R1, alo, ahi, False, rtol=2e-13, split_x=sx)
        b_d = solve_pot_dop853(p, Vfn, R1, blo, bhi, True, rtol=2e-13, split_x=sx)
        a_r2 = solve_pot_dop853(p, Vfn, R2, alo, ahi, False, rtol=2e-13, split_x=sx)
        b_r2 = solve_pot_dop853(p, Vfn, R2, blo, bhi, True, rtol=2e-13, split_x=sx)
        a_tl = solve_pot_dop853(p, Vfn, R1, alo, ahi, False, rtol=1e-11, split_x=sx)
        b_tl = solve_pot_dop853(p, Vfn, R1, blo, bhi, True, rtol=1e-11, split_x=sx)
        ratio = b_d / a_d
        stab_R = max(abs(a_r2 - a_d), abs(b_r2 - b_d), abs((b_r2 / a_r2) - ratio))
        stab_tol = max(abs(a_tl - a_d), abs(b_tl - b_d), abs((b_tl / a_tl) - ratio))
        r_lo, r_hi = benches[(label, pnum, pden)]
        inside = (r_lo <= Fraction(ratio) <= r_hi)
        assert inside, f"{label} p={pnum}/{pden}: {ratio} outside hex box"
        assert stab_R < 1e-9 and stab_tol < 1e-9
        print(
            f"  {label:18s} p={pnum}/{pden}: a={a_d:.12f}, b={b_d:.12f}, ratio={ratio:.12f} | "
            f"dR={stab_R:.2e}, dtol={stab_tol:.2e} | in_C99_hex={inside}"
        )

    print("")
    print("--- Cross-Check 3: Large-p Asymptotic Law (Theorem 2) ---")
    for p in [1.1, 2, 4, 8, 16, 32, 64, 128, 256]:
        a_d, b_d, r_d = solve_cone_dop853(float(p), s0=22.0, rtol=2e-13)
        print(f"  p={p:5.1f}: p*a={p*a_d:.8f}  b={b_d:.8f}  C/p={r_d/p:.8f}")

    print("")
    check_sympy_identities()
    print("ALL CROSS-CHECKS PASSED")


if __name__ == "__main__":
    main()
