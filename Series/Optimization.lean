module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open Matrix
open scoped Matrix
variable {n : Type*} [Fintype n]

/-- SciCompR 13.1. Use an outer product for u vᵀ. -/
theorem sherman_morrison [DecidableEq n] (M : Matrix n n ℝ) (u v : n → ℝ)
    (hM : M.det ≠ 0) (hd : 1 + v ⬝ᵥ (M⁻¹ *ᵥ u) ≠ 0) :
    (M + vecMulVec u v)⁻¹ =
    M⁻¹ - (1 + v ⬝ᵥ (M⁻¹ *ᵥ u))⁻¹ • (M⁻¹ * vecMulVec u v * M⁻¹) := by
  have h := M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hM)
  let W := vecMulVec u v
  let z := v ⬝ᵥ (M⁻¹ *ᵥ u)
  have e : W * M⁻¹ * W = z • W := by
    unfold W z
    rw [Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have he : (M + W) * (M⁻¹ * W * M⁻¹) = (1+z) • (W*M⁻¹) := by
    rw [add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, smul_mul_assoc, add_smul, one_smul]
  apply Matrix.inv_eq_right_inv
  rw [mul_sub, Matrix.mul_smul, he, inv_smul_smul₀ hd, add_mul, h, add_sub_cancel_right]

/-- Both DFP and BFGS use this update with (p,q) in opposite roles. -/
def secantStep (B : Matrix n n ℝ) (p q : n → ℝ) :=
  B - (p ⬝ᵥ (B *ᵥ p))⁻¹ • vecMulVec (B *ᵥ p) (B *ᵥ p) +
    (p ⬝ᵥ q)⁻¹ • vecMulVec q q

theorem outer_action (u x : n → ℝ) : vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem step_action (B : Matrix n n ℝ) (p q x : n → ℝ) :
    secantStep B p q *ᵥ x = B *ᵥ x -
      ((x ⬝ᵥ (B *ᵥ p)) / (p ⬝ᵥ (B *ᵥ p))) • (B *ᵥ p) +
      ((x ⬝ᵥ q)/(p ⬝ᵥ q)) • q := by
  unfold secantStep
  rw [add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, outer_action, outer_action,
    smul_smul, smul_smul, dotProduct_comm _ x, dotProduct_comm q x,
    div_eq_inv_mul, div_eq_inv_mul]

theorem secant_property (B : Matrix n n ℝ) (p q : n → ℝ)
    (hb : p ⬝ᵥ (B *ᵥ p) ≠ 0) (h : 0 < p ⬝ᵥ q) : secantStep B p q *ᵥ p = q := by
  rw [step_action, div_self hb, div_self h.ne', one_smul, one_smul, sub_self, zero_add]

theorem step_symmetric {B : Matrix n n ℝ} (hb : Bᵀ = B) (p q : n → ℝ) :
    (secantStep B p q)ᵀ = secantStep B p q := by
  simp [secantStep, transpose_add, transpose_sub, transpose_smul, hb, transpose_vecMulVec]

/-- Completing the square in the metric B. -/
theorem step_energy {B : Matrix n n ℝ} (hb : Bᵀ = B) (p q x : n → ℝ)
    (hp : 0 < p ⬝ᵥ (B *ᵥ p)) (h : 0 < p ⬝ᵥ q) :
    let u := x - ((x ⬝ᵥ (B *ᵥ p))/(p ⬝ᵥ (B *ᵥ p))) • p
    x ⬝ᵥ (secantStep B p q *ᵥ x) = u ⬝ᵥ (B *ᵥ u) + (x ⬝ᵥ q)^2/(p ⬝ᵥ q) := by
  have e : p ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ p) := by
    rw [dotProduct_mulVec, ← hb, vecMul_transpose, hb, dotProduct_comm]
  dsimp only
  rw [step_action, mulVec_sub, mulVec_smul]
  simp only [dotProduct_add, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, e]
  field_simp; ring

/-- SciCompR 13.2/13.3. Positive definiteness is expressed by the quadratic form. -/
theorem secant_positive {B : Matrix n n ℝ} (hb : Bᵀ = B)
    (hB : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x))
    (p q : n → ℝ) (h : 0 < p ⬝ᵥ q) (x : n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (secantStep B p q *ᵥ x) := by
  have hp : p ≠ 0 := by intro e; simp [e] at h
  let a := (x ⬝ᵥ (B *ᵥ p))/(p ⬝ᵥ (B *ᵥ p))
  rw [step_energy hb p q x (hB p hp) h]
  by_cases hu : x - a • p = 0
  · have e := sub_eq_zero.mp hu
    have ha : a ≠ 0 := by intro hz; apply hx; simpa only [hz, zero_smul] using e
    have hn : x ⬝ᵥ q ≠ 0 := by
      calc
        _ = (a • p) ⬝ᵥ q := congrArg (· ⬝ᵥ q) e
        _ = a * (p ⬝ᵥ q) := smul_dotProduct _ _ _
        _ ≠ 0 := mul_ne_zero ha h.ne'
    rw [hu, zero_dotProduct, zero_add]
    exact div_pos (sq_pos_of_ne_zero hn) h
  · exact add_pos_of_pos_of_nonneg (hB _ hu) (div_nonneg (sq_nonneg _) h.le)

end Series
end
end
