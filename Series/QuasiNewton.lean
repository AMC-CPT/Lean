module

public import Series.Optimization

@[expose] public section
noncomputable section
namespace Series

open Matrix

open scoped Matrix
variable {n : Type*} [Fintype n]

/- SciCompR 13.2–13.3. The rank-one correction is uniquely determined
   among corrections whose rows are multiples of the step. -/
def broyden (B : Matrix n n ℝ) (s y : n → ℝ) :=
  B + (s ⬝ᵥ s)⁻¹ • vecMulVec (y - B *ᵥ s) s

theorem outer_action_pair (u v w : n → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec,Matrix.of_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem broyden_secant (B : Matrix n n ℝ) (s y : n → ℝ) (hs : s ⬝ᵥ s ≠ 0) :
    broyden B s y *ᵥ s = y := by
  rw [broyden,add_mulVec,smul_mulVec,outer_action_pair,inv_smul_smul₀ hs,
    add_sub_cancel]

theorem broyden_orthogonal (B : Matrix n n ℝ) (s y x : n → ℝ) (hx : s ⬝ᵥ x = 0) :
    broyden B s y *ᵥ x = B *ᵥ x := by
  rw [broyden,add_mulVec,smul_mulVec,outer_action_pair,hx,zero_smul,smul_zero,add_zero]

theorem broyden_unique (B : Matrix n n ℝ) (s y u : n → ℝ) (hs : s ⬝ᵥ s ≠ 0)
    (h : (B + vecMulVec u s) *ᵥ s = y) :
    B + vecMulVec u s = broyden B s y := by
  rw [add_mulVec,outer_action_pair] at h
  rw [broyden,← h,add_sub_cancel_left,smul_vecMulVec,inv_smul_smul₀ hs]

/-- Equation 13.5 in expanded form. -/
def inverseBFGS (H : Matrix n n ℝ) (s y : n → ℝ) :=
  H + (s ⬝ᵥ y)⁻¹ • ((1 + (y ⬝ᵥ (H *ᵥ y))/(s ⬝ᵥ y)) • vecMulVec s s -
    vecMulVec s (H *ᵥ y) - vecMulVec (H *ᵥ y) s)

variable [DecidableEq n] {B H : Matrix n n ℝ}

theorem step_times_inverse (hh : Hᵀ = H) (hi : B*H = 1) (s y : n → ℝ) :
    secantStep B s y * H = 1 -
      (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) s +
      (s ⬝ᵥ y)⁻¹ • vecMulVec y (H *ᵥ y) := by
  have h : H*B = 1 := mul_eq_one_comm.mp hi
  rw [secantStep,add_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,
    vecMulVec_mul,vecMulVec_mul,← mulVec_transpose,← mulVec_transpose,hh,
    mulVec_mulVec,h,one_mulVec,hi]

theorem bfgs_inverse (hh : Hᵀ = H) (hi : B*H = 1) (s y : n → ℝ)
    (hb : s ⬝ᵥ (B *ᵥ s) ≠ 0) (hc : 0 < s ⬝ᵥ y) :
    (secantStep B s y)⁻¹ = inverseBFGS H s y := by
  apply Matrix.inv_eq_right_inv
  have e := step_times_inverse hh hi s y
  have d := secant_property B s y hb hc
  have h : secantStep B s y *ᵥ H *ᵥ y =
      y - (s ⬝ᵥ (B *ᵥ s))⁻¹ • ((s ⬝ᵥ y) • (B *ᵥ s)) +
      (s ⬝ᵥ y)⁻¹ • ((y ⬝ᵥ (H *ᵥ y)) • y) := by
    rw [mulVec_mulVec,e,add_mulVec,sub_mulVec,one_mulVec,smul_mulVec,
      smul_mulVec,outer_action_pair,outer_action_pair,dotProduct_comm (H *ᵥ y)]
  rw [inverseBFGS,mul_add,e,Matrix.mul_smul,mul_sub,mul_sub,Matrix.mul_smul,
    mul_vecMulVec,mul_vecMulVec,mul_vecMulVec,d,h]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,vecMulVec,
    Matrix.of_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Series
end
end
