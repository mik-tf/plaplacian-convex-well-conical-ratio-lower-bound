import PLaplacianConicalRatio.Basic

/-!
Core abstract algebra for the 1D p-Laplacian Riccati blowup monotonicity
and p-Pohozaev dilation-virial homotopy proof:
1. Riccati equality-point derivative sign (`a - b < 0`) and tail blowup differential
   inequality (`h' = (b - a) + (p - 1) * (|g2|^q - |g1|^q) >= (p - 1) * h^q > 0`).
2. Single-crossing lemma for `F(x) = u_p(x) * (R_p(x) - beta)` where `R_p` is strictly
   increasing (e.g. `(v/u)^p`).
3. Virial-convexity sign theorem (`h * I1 + I2 = 0` with `h > 0`, `I2 >= 0` -> `I1 <= 0`,
   and strict `I2 > 0` -> `I1 < 0`).
4. Monotone-crossing kernel nonnegativity `(H(x) - h) * F(x) >= 0` and homotopy monotonicity.
-/
namespace PLaplacianConicalRatio
open Lean.Grind

section
variable {R : Type} [OF R]

/-- At any equality point `g2 = g1 = g0`, the difference `(g2 - g1)'` equals
`(V - b - (p - 1)*gq) - (V - a - (p - 1)*gq) = a - b < 0`. -/
theorem riccati_crossing_deriv_neg {V a b p gq : R} (hab : a < b) :
    (V - b - (p - 1) * gq) - (V - a - (p - 1) * gq) < 0 := by
  have _ := p
  have _ := V
  have _ := gq
  grind

/-- Tail Riccati blowup differential lower bound:
if `a < b`, `1 < p`, `0 < h`, and `hq <= g2q - g1q` (from convex superadditivity of `t^q`
when `g2 < g1 < 0` and `h = g1 - g2`), then `(b - a) + (p - 1) * (g2q - g1q) >= (p - 1) * hq`
and in fact strictly exceeds `(p - 1) * hq`. -/
theorem riccati_tail_blowup_ineq {a b p hq g1q g2q : R}
    (hab : a < b) (hp : 1 < p) (hsup : hq ≤ g2q - g1q) :
    (p - 1) * hq < (b - a) + (p - 1) * (g2q - g1q) := by
  have hp1 : 0 ≤ p - 1 := by grind
  have hm : (p - 1) * hq ≤ (p - 1) * (g2q - g1q) := mul_le_mul_of_nonneg_left hp1 hsup
  grind

/-- Single-crossing lemma for `F(x) = u_p(x) * (Rp(x) - beta)` where `Rp` is strictly
increasing (specifically `Rp = (v/u)^p`), `u_p > 0`, and `Rp(s) = beta`. -/
theorem flux_single_crossing_lt {Rp u_p : R → R} {s beta x : R}
    (hxs : x < s) (hRp_mono : Rp x < Rp s) (hu : 0 < u_p x) (hcross : Rp s = beta) :
    u_p x * (Rp x - beta) < 0 := by
  have _ := hxs
  have hneg : 0 < -(Rp x - beta) := by grind
  have hp : 0 < u_p x * (-(Rp x - beta)) := mul_pos hu hneg
  grind

theorem flux_single_crossing_eq {Rp u_p : R → R} {s beta : R}
    (hcross : Rp s = beta) :
    u_p s * (Rp s - beta) = 0 := by
  grind

theorem flux_single_crossing_gt {Rp u_p : R → R} {s beta x : R}
    (hsx : s < x) (hRp_mono : Rp s < Rp x) (hu : 0 < u_p x) (hcross : Rp s = beta) :
    0 < u_p x * (Rp x - beta) := by
  have _ := hsx
  have hpos : 0 < Rp x - beta := by grind
  exact mul_pos hu hpos

/-- Pointwise nonnegativity of the virial-convexity kernel `(H(x) - h) * F(x)`
when `H` is nondecreasing relative to `h` at the crossing `s`. -/
theorem virial_kernel_nonneg_left {Hval h Fval : R}
    (hH : Hval ≤ h) (hF : Fval < 0) :
    0 ≤ (Hval - h) * Fval := by
  have ha : 0 ≤ h - Hval := by grind
  have hb : 0 ≤ -Fval := by grind
  have hm : 0 ≤ (h - Hval) * (-Fval) := mul_nonneg ha hb
  grind

theorem virial_kernel_nonneg_right {Hval h Fval : R}
    (hH : h ≤ Hval) (hF : 0 < Fval) :
    0 ≤ (Hval - h) * Fval := by
  have ha : 0 ≤ Hval - h := by grind
  have hb : 0 ≤ Fval := by grind
  exact mul_nonneg ha hb

theorem virial_kernel_strict_left {Hval h Fval : R}
    (hH : Hval < h) (hF : Fval < 0) :
    0 < (Hval - h) * Fval := by
  have ha : 0 < h - Hval := by grind
  have hb : 0 < -Fval := by grind
  have hm : 0 < (h - Hval) * (-Fval) := mul_pos ha hb
  grind

theorem virial_kernel_strict_right {Hval h Fval : R}
    (hH : h < Hval) (hF : 0 < Fval) :
    0 < (Hval - h) * Fval := by
  have ha : 0 < Hval - h := by grind
  exact mul_pos ha hF

/-- Virial-convexity sign theorem:
from `h * I1 + I2 = 0` with `0 < h` and `0 ≤ I2`, deduce `I1 ≤ 0`. -/
theorem virial_sign_nonpos {h I1 I2 : R}
    (hh : 0 < h) (hI2 : 0 ≤ I2) (hvir : h * I1 + I2 = 0) :
    I1 ≤ 0 := by
  by_cases hi : 0 ≤ -I1
  · grind
  · have hip : 0 < I1 := by grind
    have hp : 0 < h * I1 := mul_pos hh hip
    grind

/-- Strict virial-convexity sign theorem:
from `h * I1 + I2 = 0` with `0 < h` and `0 < I2`, deduce `I1 < 0`. -/
theorem virial_sign_strict_neg {h I1 I2 : R}
    (hh : 0 < h) (hI2 : 0 < I2) (hvir : h * I1 + I2 = 0) :
    I1 < 0 := by
  by_cases hi : I1 < 0
  · exact hi
  · have hnn : 0 ≤ I1 := by grind
    have hp : 0 ≤ h * I1 := mul_nonneg (by grind) hnn
    grind

/-- Homotopy monotonicity & strict separation. -/
theorem homotopy_lower_bound {f0 f1 L : R}
    (hdec : f1 ≤ f0) (hlim : L ≤ f1) :
    L ≤ f0 := by
  grind

theorem homotopy_strict_lower_bound {f0 f1 L : R}
    (hdrop : f1 < f0) (hlim : L ≤ f1) :
    L < f0 := by
  grind

end

end PLaplacianConicalRatio
