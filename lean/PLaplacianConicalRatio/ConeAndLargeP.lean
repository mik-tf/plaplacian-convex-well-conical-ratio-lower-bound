import PLaplacianConicalRatio.Basic

/-!
p-Pohozaev virial identity, linear-cone characterization, convex slope monotonicity,
scaling invariance, and the elementary two-estimate large-p asymptotic algebra.
-/
namespace PLaplacianConicalRatio
open Lean.Grind

section
variable {R : Type} [OF R]

/-- p-Pohozaev virial identity algebraic closure:
from `(p - 1) * K = IU + IxUp - lam` and `K + IU = lam` (normalized `int u^p = 1`),
deduce `IU + IxUp / p = lam`. -/
theorem p_pohozaev_virial_rearrange {p K IU IxUp lam : R}
    (hp : 0 < p)
    (hvir : (p - 1) * K = IU + IxUp - lam)
    (hray : K + IU = lam) :
    IU + IxUp / p = lam := by
  have hpne : p ≠ 0 := by grind
  have hinv : p * p⁻¹ = 1 := Field.mul_inv_cancel hpne
  have h1 : p * IU + IxUp = p * lam := by grind
  have h2 : IxUp / p = IxUp * p⁻¹ := by grind
  grind

/-- For a linear cone `V(x) = c * x`, `V(x)/x + c/p = (1 + 1/p) * c` for `x ≠ 0, p ≠ 0`. -/
theorem linear_cone_p_virial_const {c x p : R} (hx : x ≠ 0) (hp : p ≠ 0) :
    (c * x) / x + c / p = (1 + 1 / p) * c := by
  have hinvx : x * x⁻¹ = 1 := Field.mul_inv_cancel hx
  have hinvp : p * p⁻¹ = 1 := Field.mul_inv_cancel hp
  have h1 : (c * x) / x = c := by grind
  have h2 : c / p = c * p⁻¹ := by grind
  have h3 : 1 / p = p⁻¹ := by grind
  grind

/-- Conversely, integrating `(x^p V(x))' = (p + 1) c x^p` from `V(0) = 0` yields
`x^p V(x) = c (x^p * x)`, which cancels `x^p > 0` to `V(x) = c * x`. -/
theorem linear_cone_of_integrated_p_ode {xp Vval c x : R}
    (hxp : 0 < xp) (hint : xp * Vval = c * (xp * x)) :
    Vval = c * x := by
  have hne : xp ≠ 0 := by grind
  have hinv : xp * xp⁻¹ = 1 := Field.mul_inv_cancel hne
  grind

/-- Convexity slope monotonicity: for convex `V` with `V(0) = 0`,
`x2 * V1 ≤ x1 * V2` implies `V1 / x1 ≤ V2 / x2` for `0 < x1, x2`. -/
theorem convex_slope_mono {V1 V2 x1 x2 : R}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hconv : x2 * V1 ≤ x1 * V2) :
    V1 / x1 ≤ V2 / x2 := by
  have hi1 : 0 < x1⁻¹ := inv_pos hx1
  have hi2 : 0 < x2⁻¹ := inv_pos hx2
  have hprod : 0 < x1⁻¹ * x2⁻¹ := mul_pos hi1 hi2
  have hmul : (x2 * V1) * (x1⁻¹ * x2⁻¹) ≤ (x1 * V2) * (x1⁻¹ * x2⁻¹) :=
    mul_le_mul_of_nonneg_right (by grind : 0 ≤ x1⁻¹ * x2⁻¹) hconv
  have hne1 : x1 ≠ 0 := by grind
  have hne2 : x2 ≠ 0 := by grind
  have h1 : x1 * x1⁻¹ = 1 := Field.mul_inv_cancel hne1
  have h2 : x2 * x2⁻¹ = 1 := Field.mul_inv_cancel hne2
  grind

/-- Scaling invariance of `b / a` under positive amplitude rescaling `s = c^(p/(p+1)) > 0`. -/
theorem scaling_invariance_ratio {a b s : R} (ha : a ≠ 0) (hs : s ≠ 0) :
    (s * b) / (s * a) = b / a := by
  have hsa : s * a ≠ 0 := by
    intro h
    have hsinv : s * s⁻¹ = 1 := Field.mul_inv_cancel hs
    grind
  have hinv_sa : (s * a) * (s * a)⁻¹ = 1 := Field.mul_inv_cancel hsa
  have hinv_a : a * a⁻¹ = 1 := Field.mul_inv_cancel ha
  have hinv_s : s * s⁻¹ = 1 := Field.mul_inv_cancel hs
  grind

/-- Large-p Neumann descending ramp quotient algebra:
`(L^(1-p)) / (L / (p + 1)) + (L^2 / ((p+1)*(p+2))) / (L / (p+1)) = (p + 1) / Lp + L / (p + 2)`
where `Lp = L^p > 0` and `L1mp = L / Lp` represents `L^(1-p)`. -/
theorem large_p_a_ramp_quotient {p L Lp : R}
    (hp : 0 < p) (hL : 0 < L) (hLp : 0 < Lp) :
    (L / Lp) / (L / (p + 1)) + ((L * L) / ((p + 1) * (p + 2))) / (L / (p + 1)) =
    (p + 1) / Lp + L / (p + 2) := by
  have hneL : L ≠ 0 := by grind
  have hneLp : Lp ≠ 0 := by grind
  have hnep1 : p + 1 ≠ 0 := by grind
  have hnep2 : p + 2 ≠ 0 := by grind
  have iL : L * L⁻¹ = 1 := Field.mul_inv_cancel hneL
  have iLp : Lp * Lp⁻¹ = 1 := Field.mul_inv_cancel hneLp
  have ip1 : (p + 1) * (p + 1)⁻¹ = 1 := Field.mul_inv_cancel hnep1
  have ip2 : (p + 2) * (p + 2)⁻¹ = 1 := Field.mul_inv_cancel hnep2
  have hne_den : L / (p + 1) ≠ 0 := by
    have hp1_pos : 0 < p + 1 := by grind
    have hd : 0 < L / (p + 1) := div_pos hL hp1_pos
    grind
  have iden : (L / (p + 1)) * (L / (p + 1))⁻¹ = 1 := Field.mul_inv_cancel hne_den
  have hne_p12 : (p + 1) * (p + 2) ≠ 0 := by
    have hprod : 0 < (p + 1) * (p + 2) := mul_pos (by grind) (by grind)
    grind
  have ip12 : ((p + 1) * (p + 2)) * ((p + 1) * (p + 2))⁻¹ = 1 := Field.mul_inv_cancel hne_p12
  grind

/-- Large-p Neumann Holder lower bound algebra:
from `0 ≤ K`, `0 ≤ M`, `K + M = a`, `0 < p`, and `1 - M ≤ p * H` with `H ≤ a`,
deduce `1 ≤ (p + 1) * a` and `p / (p + 1) ≤ p * a`. -/
theorem large_p_a_lower_ineq {p K M H a : R}
    (hp : 0 < p) (hK : 0 ≤ K) (_hM : 0 ≤ M) (hsum : K + M = a)
    (hH : H ≤ a) (hholder : 1 - M ≤ p * H) :
    p / (p + 1) ≤ p * a := by
  have _ := hK
  have hMa : M ≤ a := by grind
  have hpa : p * H ≤ p * a := mul_le_mul_of_nonneg_left (by grind) hH
  have h1 : 1 ≤ (p + 1) * a := by grind
  have hp1 : 0 < p + 1 := by grind
  have h2 : p ≤ p * ((p + 1) * a) := by
    have hm : p * 1 ≤ p * ((p + 1) * a) := mul_le_mul_of_nonneg_left (by grind) h1
    grind
  have hinv_pos : 0 < (p + 1)⁻¹ := inv_pos hp1
  have hne : p + 1 ≠ 0 := by grind
  have hip : (p + 1) * (p + 1)⁻¹ = 1 := Field.mul_inv_cancel hne
  have hdiv : p / (p + 1) = p * (p + 1)⁻¹ := by grind
  have hdiv2 : p * a = (p * ((p + 1) * a)) * (p + 1)⁻¹ := by grind
  have hm2 : p * (p + 1)⁻¹ ≤ (p * ((p + 1) * a)) * (p + 1)⁻¹ :=
    mul_le_mul_of_nonneg_right (by grind : 0 ≤ (p + 1)⁻¹) h2
  grind

/-- Large-p Dirichlet symmetric tent quotient algebra. -/
theorem large_p_b_tent_quotient {p L Lp : R}
    (hp : 0 < p) (hL : 0 < L) (hLp : 0 < Lp) :
    (2 * (L / Lp)) / (2 * L / (p + 1)) + ((2 * L * L) / (p + 1)) / (2 * L / (p + 1)) =
    (p + 1) / Lp + L := by
  have h2 : (2 : R) ≠ 0 := by grind
  have i2 : (2 : R) * (2 : R)⁻¹ = 1 := Field.mul_inv_cancel h2
  have hneL : L ≠ 0 := by grind
  have hneLp : Lp ≠ 0 := by grind
  have hnep1 : p + 1 ≠ 0 := by grind
  have iL : L * L⁻¹ = 1 := Field.mul_inv_cancel hneL
  have iLp : Lp * Lp⁻¹ = 1 := Field.mul_inv_cancel hneLp
  have ip1 : (p + 1) * (p + 1)⁻¹ = 1 := Field.mul_inv_cancel hnep1
  have hp1_pos : 0 < p + 1 := by grind
  have h2L : 0 < 2 * L := mul_pos (by grind) hL
  have hden_pos : 0 < 2 * L / (p + 1) := div_pos h2L hp1_pos
  have hne_den : 2 * L / (p + 1) ≠ 0 := by grind
  have iden : (2 * L / (p + 1)) * (2 * L / (p + 1))⁻¹ = 1 := Field.mul_inv_cancel hne_den
  grind

/-- Large-p Dirichlet trace lower bound algebra:
from `c * (1 - b * cp / p) ≤ b` with `0 < p, 0 < c, 0 ≤ cp`, deduce `c ≤ b * (1 + c * cp / p)`. -/
theorem large_p_b_lower_ineq {p b c cp : R}
    (hp : 0 < p) (_hc : 0 < c) (_hcp : 0 ≤ cp)
    (htrace : c * (1 - b * cp / p) ≤ b) :
    c ≤ b * (1 + c * cp / p) := by
  have hnep : p ≠ 0 := by grind
  have ip : p * p⁻¹ = 1 := Field.mul_inv_cancel hnep
  grind

end

end PLaplacianConicalRatio
