import PLaplacianConicalRatio.Basic

/-!
Ordered-field interval arithmetic audit lemmas and exact rational verification of the
certified conical bounds `C_Airy(p)` (`p in {3/2, 2, 3, 4, 6, 8, 12, 16}`) and
benchmark strict inequalities (`x^2`, `x^4`, `(|x|-1)_+`) generated directly from the
hexadecimal endpoints in `results/cert_plaplacian_cone.txt` via
`code/gen_lean_interval_audit.py`.
-/
namespace PLaplacianConicalRatio
open Lean.Grind

section
variable {R : Type} [OF R]

/-- Outward interval division enclosure:
if `0 < nlo ≤ num ≤ nhi` and `0 < dlo ≤ den ≤ dhi`, then
`nlo / dhi ≤ num / den ≤ nhi / dlo`. -/
theorem interval_div_enclosure {nlo num nhi dlo den dhi : R}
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
theorem ratio_strict_gt_of_enclosures {C Chi bench_lo bench : R}
    (hC : C ≤ Chi) (hsep : Chi < bench_lo) (hb : bench_lo ≤ bench) :
    C < bench := by
  grind

end

/-! ### Exact rational lower/upper bounds `[C_lo(idx), C_hi(idx)]` from `results/cert_plaplacian_cone.txt` -/

def coneRatioLowerNum : Nat → Nat
  | 0 => 1865015804692  -- p=3/2
  | 1 => 2294977954811  -- p=2/1
  | 2 => 3188756469769  -- p=3/1
  | 3 => 4115248370856  -- p=4/1
  | 4 => 6021350149785  -- p=6/1
  | 5 => 7964124717498  -- p=8/1
  | 6 => 11898001624091  -- p=12/1
  | 7 => 15860952800878  -- p=16/1
  | _ => 0

def coneRatioUpperNum : Nat → Nat
  | 0 => 1865015804871  -- p=3/2
  | 1 => 2294977955064  -- p=2/1
  | 2 => 3188756470245  -- p=3/1
  | 3 => 4115248391688  -- p=4/1
  | 4 => 6021350342406  -- p=6/1
  | 5 => 7964125211028  -- p=8/1
  | 6 => 11898002804501  -- p=12/1
  | 7 => 15860955002567  -- p=16/1
  | _ => 0

def coneDen : Nat := 1000000000000

/-- Certified strict monotonicity `C_Airy(p_k) < C_Airy(p_{k+1})` across the 8 sampled
exponents `p in {3/2, 2, 3, 4, 6, 8, 12, 16}` via `upper(k) < lower(k+1)`. -/
theorem cone_constants_strictly_increasing :
    coneRatioUpperNum 0 < coneRatioLowerNum 1 ∧
    coneRatioUpperNum 1 < coneRatioLowerNum 2 ∧
    coneRatioUpperNum 2 < coneRatioLowerNum 3 ∧
    coneRatioUpperNum 3 < coneRatioLowerNum 4 ∧
    coneRatioUpperNum 4 < coneRatioLowerNum 5 ∧
    coneRatioUpperNum 5 < coneRatioLowerNum 6 ∧
    coneRatioUpperNum 6 < coneRatioLowerNum 7 := by
  decide

/-- Certified strict separation of harmonic `x^2`, quartic `x^4`, and flat-bottom
`(|x|-1)_+` benchmark ratios above `C_Airy(p)` at `p in {3/2, 2, 3, 4}`. -/
theorem benchmarks_strict_above_cone :
    coneRatioUpperNum 0 < 2251176294206 ∧  -- x^2 (harmonic) p=3/2
    coneRatioUpperNum 1 < 2999999969924 ∧  -- x^2 (harmonic) p=2/1
    coneRatioUpperNum 2 < 4961217058217 ∧  -- x^2 (harmonic) p=3/1
    coneRatioUpperNum 3 < 7608264050600 ∧  -- x^2 (harmonic) p=4/1
    coneRatioUpperNum 0 < 2561578909394 ∧  -- x^4 (quartic) p=3/2
    coneRatioUpperNum 1 < 3583373136049 ∧  -- x^4 (quartic) p=2/1
    coneRatioUpperNum 2 < 6778908660505 ∧  -- x^4 (quartic) p=3/1
    coneRatioUpperNum 3 < 12290732425485 ∧  -- x^4 (quartic) p=4/1
    coneRatioUpperNum 0 < 2414377242968 ∧  -- (|x|-1)_+ (flat) p=3/2
    coneRatioUpperNum 1 < 3360585114225 ∧  -- (|x|-1)_+ (flat) p=2/1
    coneRatioUpperNum 2 < 6462134324101 ∧  -- (|x|-1)_+ (flat) p=3/1
    coneRatioUpperNum 3 < 12302080823362  -- (|x|-1)_+ (flat) p=4/1
    := by
  decide

end PLaplacianConicalRatio
