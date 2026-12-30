/-!
Zero-Mathlib ordered-field prelude for the 1D p-Laplacian conical eigenvalue
ratio lower-bound formalization (`PLaplacianConicalRatio`).
-/
namespace PLaplacianConicalRatio
open Lean.Grind

class OF (R : Type) extends Field R, LE R, LT R, Std.IsLinearOrder R, OrderedRing R,
  Std.LawfulOrderLT R

instance : OF Rat where

instance (R : Type) [OF R] : NatCast R := Lean.Grind.Semiring.natCast

section
variable {R : Type} [OF R]

theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Lean.Grind.OrderedRing.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h := Lean.Grind.OrderedRing.mul_nonneg hnx hnx
    grind

theorem sq_pos {x : R} (hx : 0 < x) : 0 < x * x := by
  have h1 : 0 ≤ x * x := sq_nonneg x
  by_cases hz : x * x = 0
  · have : x = 0 := by grind
    grind
  · grind

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h0 : 0 ≤ a * b := mul_nonneg (by grind) (by grind)
  by_cases hz : a * b = 0
  · have : a = 0 ∨ b = 0 := by grind
    grind
  · grind

theorem inv_pos {a : R} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel hne
  by_cases hi : a⁻¹ ≤ 0
  · have hneg : 0 ≤ -a⁻¹ := by grind
    have hm : 0 ≤ a * (-a⁻¹) := mul_nonneg (by grind) hneg
    have : a * (-a⁻¹) = -(a * a⁻¹) := by grind
    grind
  · grind

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := inv_pos hb
  have hmul : 0 < a * b⁻¹ := mul_pos ha hinv
  have hdef : a / b = a * b⁻¹ := by grind
  grind

theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 < b⁻¹ := inv_pos hb
  have hmul : 0 ≤ a * b⁻¹ := mul_nonneg ha (by grind)
  have hdef : a / b = a * b⁻¹ := by grind
  grind

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hdiff : 0 ≤ c * (b - a) := mul_nonneg hc (by grind)
  grind

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have hdiff : 0 ≤ (b - a) * c := mul_nonneg (by grind) hc
  grind

theorem mul_lt_mul_of_pos_left {a b c : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  have hdiff : 0 < c * (b - a) := mul_pos hc (by grind)
  grind

theorem mul_lt_mul_of_pos_right {a b c : R} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  have hdiff : 0 < (b - a) * c := mul_pos (by grind) hc
  grind

theorem div_le_div_of_nonneg_left {a b c : R} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  have hinv : 0 < c⁻¹ := inv_pos hc
  have hdiff : 0 ≤ (b - a) * c⁻¹ := mul_nonneg (by grind) (by grind)
  have h1 : a / c = a * c⁻¹ := by grind
  have h2 : b / c = b * c⁻¹ := by grind
  grind

def rpow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow x n * x

theorem rpow_nonneg {x : R} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ rpow x n
  | 0 => by simp [rpow]; grind
  | n + 1 => by
    have ih : 0 ≤ rpow x n := rpow_nonneg hx n
    have hmul : 0 ≤ rpow x n * x := mul_nonneg ih hx
    simpa [rpow] using hmul

theorem rpow_lt_rpow {a b : R} (ha : 0 ≤ a) (hab : a < b) :
    ∀ n : Nat, 0 < n → rpow a n < rpow b n
  | 0, hn => by omega
  | 1, _ => by simp [rpow]; grind
  | n + 2, _ => by
    have ih : rpow a (n + 1) < rpow b (n + 1) := rpow_lt_rpow ha hab (n + 1) (by omega)
    have ha_pow : 0 ≤ rpow a (n + 1) := rpow_nonneg ha (n + 1)
    have hb_pos : 0 < b := by grind
    have h1 : rpow a (n + 1) * a ≤ rpow a (n + 1) * b :=
      mul_le_mul_of_nonneg_left ha_pow (by grind)
    have h2 : rpow a (n + 1) * b < rpow b (n + 1) * b :=
      mul_lt_mul_of_pos_right hb_pos ih
    change rpow a (n + 1) * a < rpow b (n + 1) * b
    grind

theorem superadd_rpow {B h : R} (hB : 0 ≤ B) (hh : 0 ≤ h) :
    ∀ n : Nat, 0 < n → rpow h n ≤ rpow (B + h) n - rpow B n
  | 0, hn => by omega
  | 1, _ => by simp [rpow]; grind
  | n + 2, _ => by
    have ih : rpow h (n + 1) ≤ rpow (B + h) (n + 1) - rpow B (n + 1) :=
      superadd_rpow hB hh (n + 1) (by omega)
    have hBp : 0 ≤ rpow B (n + 1) := rpow_nonneg hB (n + 1)
    have hhp : 0 ≤ rpow h (n + 1) := rpow_nonneg hh (n + 1)
    have hBh : 0 ≤ B + h := by grind
    have h1 : rpow B (n + 1) * B + rpow h (n + 1) * h ≤
        rpow B (n + 1) * (B + h) + rpow h (n + 1) * (B + h) := by
      have hm1 : rpow B (n + 1) * B ≤ rpow B (n + 1) * (B + h) :=
        mul_le_mul_of_nonneg_left hBp (by grind)
      have hm2 : rpow h (n + 1) * h ≤ rpow h (n + 1) * (B + h) :=
        mul_le_mul_of_nonneg_left hhp (by grind)
      grind
    have h2 : (rpow B (n + 1) + rpow h (n + 1)) * (B + h) ≤ rpow (B + h) (n + 1) * (B + h) :=
      mul_le_mul_of_nonneg_right hBh (by grind)
    change rpow h (n + 1) * h ≤ rpow (B + h) (n + 1) * (B + h) - rpow B (n + 1) * B
    grind

end

end PLaplacianConicalRatio
