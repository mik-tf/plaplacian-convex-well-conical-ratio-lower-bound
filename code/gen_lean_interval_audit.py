"""Generate and verify lean/PLaplacianConicalRatio/IntervalAudit.lean directly
from the exact IEEE-754 binary64 hexadecimal interval endpoints in
results/cert_plaplacian_cone.txt (zero manual transcription).
"""
from fractions import Fraction
from pathlib import Path
import re

SCALE = 10**12


def floor_scaled(hex_str: str) -> int:
    f = Fraction(float.fromhex(hex_str))
    return (f.numerator * SCALE) // f.denominator


def ceil_scaled(hex_str: str) -> int:
    f = Fraction(float.fromhex(hex_str))
    return (f.numerator * SCALE + f.denominator - 1) // f.denominator


def parse_receipt(cert_path: Path):
    txt = cert_path.read_text(encoding="utf-8")
    cone_pat = re.compile(
        r"C_(\d+)_(\d+)\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\]"
    )
    cone_order = [(3, 2), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (12, 1), (16, 1)]
    cone = {}
    cone_raw = {}
    for m in cone_pat.finditer(txt):
        key = (int(m.group(1)), int(m.group(2)))
        assert key not in cone, f"Duplicate C_{key} entry in {cert_path}"
        c_lo_frac = Fraction(float.fromhex(m.group(3)))
        c_hi_frac = Fraction(float.fromhex(m.group(4)))
        assert 0 < c_lo_frac < c_hi_frac, f"Invalid cone interval order for {key}"
        cone_raw[key] = (c_lo_frac, c_hi_frac)
        cone[key] = (floor_scaled(m.group(3)), ceil_scaled(m.group(4)))
    for k in cone_order:
        assert k in cone, f"Missing C_{k} entry in {cert_path}"

    ab_pat = re.compile(
        r"p=\s*(\d+)/(\d+):\s+a\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\].*?\n"
        r"\s+b\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\]",
        re.M,
    )
    seen_ab = set()
    for m in ab_pat.finditer(txt):
        key = (int(m.group(1)), int(m.group(2)))
        assert key not in seen_ab, f"Duplicate (a,b) entry for {key} in {cert_path}"
        seen_ab.add(key)
        a_lo = Fraction(float.fromhex(m.group(3)))
        a_hi = Fraction(float.fromhex(m.group(4)))
        b_lo = Fraction(float.fromhex(m.group(5)))
        b_hi = Fraction(float.fromhex(m.group(6)))
        assert 0 < a_lo < a_hi and 0 < b_lo < b_hi
        c_lo_exact = b_lo / a_hi
        c_hi_exact = b_hi / a_lo
        assert cone_raw[key][0] <= c_lo_exact, f"Inward C_lo for {key}"
        assert cone_raw[key][1] >= c_hi_exact, f"Inward C_hi for {key}"
        assert cone[key][0] <= (c_lo_exact.numerator * SCALE) // c_lo_exact.denominator
        assert cone[key][1] >= (c_hi_exact.numerator * SCALE + c_hi_exact.denominator - 1) // c_hi_exact.denominator
    assert seen_ab == set(cone_order), f"Incomplete (a,b) entries: {seen_ab} != {set(cone_order)}"

    bench_pat = re.compile(
        r"^\s*(x\^2 \(harmonic\)|x\^4 \(quartic\)|\(\|x\|-1\)_\+ \(flat\))\s+p=(\d+)/(\d+):\s+"
        r"ratio\s+in\s+\[(0x[0-9a-fp.+_-]+),\s*(0x[0-9a-fp.+_-]+)\]",
        re.M,
    )
    bench = {}
    for m in bench_pat.finditer(txt):
        key = (m.group(1), int(m.group(2)), int(m.group(3)))
        assert key not in bench, f"Duplicate benchmark {key} in {cert_path}"
        r_lo_frac = Fraction(float.fromhex(m.group(4)))
        r_hi_frac = Fraction(float.fromhex(m.group(5)))
        assert 0 < r_lo_frac < r_hi_frac, f"Invalid benchmark interval order for {key}"
        bench[key] = floor_scaled(m.group(4))

    expected_benches = [
        ("x^2 (harmonic)", 3, 2), ("x^2 (harmonic)", 2, 1), ("x^2 (harmonic)", 3, 1), ("x^2 (harmonic)", 4, 1),
        ("x^4 (quartic)", 3, 2), ("x^4 (quartic)", 2, 1), ("x^4 (quartic)", 3, 1), ("x^4 (quartic)", 4, 1),
        ("(|x|-1)_+ (flat)", 3, 2), ("(|x|-1)_+ (flat)", 2, 1), ("(|x|-1)_+ (flat)", 3, 1), ("(|x|-1)_+ (flat)", 4, 1),
    ]
    for key in expected_benches:
        assert key in bench, f"Missing benchmark {key}"
    return cone_order, cone, expected_benches, bench


def render_lean(cone_order, cone, expected_benches, bench) -> str:
    lo_lines = "\n".join(f"  | {i} => {cone[k][0]}  -- p={k[0]}/{k[1]}" for i, k in enumerate(cone_order))
    hi_lines = "\n".join(f"  | {i} => {cone[k][1]}  -- p={k[0]}/{k[1]}" for i, k in enumerate(cone_order))
    inc_lines = " ∧\n".join(
        f"    coneRatioUpperNum {i} < coneRatioLowerNum {i+1}"
        for i in range(len(cone_order) - 1)
    )
    idx_map = {k: i for i, k in enumerate(cone_order)}
    bench_lines = "\n".join(
        f"    coneRatioUpperNum {idx_map[(pn, pd)]} < {bench[(label, pn, pd)]}"
        + (" ∧" if i + 1 < len(expected_benches) else "")
        + f"  -- {label} p={pn}/{pd}"
        for i, (label, pn, pd) in enumerate(expected_benches)
    )
    return f"""import PLaplacianConicalRatio.Basic

/-!
Ordered-field interval arithmetic audit lemmas and exact rational verification of the
certified conical bounds `C_Airy(p)` (`p in {{3/2, 2, 3, 4, 6, 8, 12, 16}}`) and
benchmark strict inequalities (`x^2`, `x^4`, `(|x|-1)_+`) generated directly from the
hexadecimal endpoints in `results/cert_plaplacian_cone.txt` via
`code/gen_lean_interval_audit.py`.
-/
namespace PLaplacianConicalRatio
open Lean.Grind

section
variable {{R : Type}} [OF R]

/-- Outward interval division enclosure:
if `0 < nlo ≤ num ≤ nhi` and `0 < dlo ≤ den ≤ dhi`, then
`nlo / dhi ≤ num / den ≤ nhi / dlo`. -/
theorem interval_div_enclosure {{nlo num nhi dlo den dhi : R}}
    (hnlo : 0 < nlo) (hnl : nlo ≤ num) (hnh : num ≤ nhi)
    (hdlo : 0 < dlo) (hdl : dlo ≤ den) (hdh : den ≤ dhi) :
    nlo / dhi ≤ num / den ∧ num / den ≤ nhi / dlo := by
  have hden_pos : 0 < den := by grind
  have hdhi_pos : 0 < dhi := by grind
  have hinv_den : 0 < den⁻¹ := inv_pos hden_pos
  have hinv_dlo : 0 < dlo⁻¹ := inv_pos hdlo
  have hinv_dhi : 0 < dhi⁻¹ := inv_pos hdhi_pos
  have hinv1 : dhi⁻¹ ≤ den⁻¹ := by
    have hprod_pos : 0 ≤ den⁻¹ * dhi⁻¹ := mul_nonneg (by grind) (by grind)
    have hmul : (den * (den⁻¹ * dhi⁻¹)) ≤ (dhi * (den⁻¹ * dhi⁻¹)) :=
      mul_le_mul_of_nonneg_right hprod_pos hdh
    have hne_den : den ≠ 0 := by grind
    have hne_dhi : dhi ≠ 0 := by grind
    have hi1 : den * den⁻¹ = 1 := Field.mul_inv_cancel hne_den
    have hi2 : dhi * dhi⁻¹ = 1 := Field.mul_inv_cancel hne_dhi
    grind
  have hinv2 : den⁻¹ ≤ dlo⁻¹ := by
    have hprod_pos : 0 ≤ dlo⁻¹ * den⁻¹ := mul_nonneg (by grind) (by grind)
    have hmul : (dlo * (dlo⁻¹ * den⁻¹)) ≤ (den * (dlo⁻¹ * den⁻¹)) :=
      mul_le_mul_of_nonneg_right hprod_pos hdl
    have hne_dlo : dlo ≠ 0 := by grind
    have hne_den : den ≠ 0 := by grind
    have hi1 : dlo * dlo⁻¹ = 1 := Field.mul_inv_cancel hne_dlo
    have hi2 : den * den⁻¹ = 1 := Field.mul_inv_cancel hne_den
    grind
  have hd_nlo : nlo / dhi = nlo * dhi⁻¹ := by grind
  have hd_num : num / den = num * den⁻¹ := by grind
  have hd_nhi : nhi / dlo = nhi * dlo⁻¹ := by grind
  constructor
  · have hm1 : nlo * dhi⁻¹ ≤ nlo * den⁻¹ := mul_le_mul_of_nonneg_left (by grind) hinv1
    have hm2 : nlo * den⁻¹ ≤ num * den⁻¹ := mul_le_mul_of_nonneg_right (by grind) hnl
    grind
  · have hm1 : num * den⁻¹ ≤ nhi * den⁻¹ := mul_le_mul_of_nonneg_right (by grind) hnh
    have hm2 : nhi * den⁻¹ ≤ nhi * dlo⁻¹ := mul_le_mul_of_nonneg_left (by grind) hinv2
    grind

/-- Strict benchmark separation from certified interval enclosures. -/
theorem ratio_strict_gt_of_enclosures {{C Chi bench_lo bench : R}}
    (hC : C ≤ Chi) (hsep : Chi < bench_lo) (hb : bench_lo ≤ bench) :
    C < bench := by
  grind

end

/-! ### Exact rational lower/upper bounds `[C_lo(idx), C_hi(idx)]` from `results/cert_plaplacian_cone.txt` -/

def coneRatioLowerNum : Nat → Nat
{lo_lines}
  | _ => 0

def coneRatioUpperNum : Nat → Nat
{hi_lines}
  | _ => 0

def coneDen : Nat := 1000000000000

/-- Certified strict monotonicity `C_Airy(p_k) < C_Airy(p_{{k+1}})` across the 8 sampled
exponents `p in {{3/2, 2, 3, 4, 6, 8, 12, 16}}` via `upper(k) < lower(k+1)`. -/
theorem cone_constants_strictly_increasing :
{inc_lines} := by
  decide

/-- Certified strict separation of harmonic `x^2`, quartic `x^4`, and flat-bottom
`(|x|-1)_+` benchmark ratios above `C_Airy(p)` at `p in {{3/2, 2, 3, 4}}`. -/
theorem benchmarks_strict_above_cone :
{bench_lines}
    := by
  decide

end PLaplacianConicalRatio
"""


def main():
    root = Path(__file__).resolve().parent.parent
    cert_path = root / "results" / "cert_plaplacian_cone.txt"
    lean_path = root / "lean" / "PLaplacianConicalRatio" / "IntervalAudit.lean"
    cone_order, cone, expected_benches, bench = parse_receipt(cert_path)
    lean_src = render_lean(cone_order, cone, expected_benches, bench)
    lean_path.write_text(lean_src, encoding="utf-8")
    print(f"Generated {lean_path} from {cert_path} ({len(cone)} cone + {len(expected_benches)} benchmark intervals).")


if __name__ == "__main__":
    main()
