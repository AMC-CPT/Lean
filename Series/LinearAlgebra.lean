module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open Matrix
open scoped Matrix
variable {m n p q : Type*}

/- SciCompR 9.1–9.3. Dimensions are part of the types. -/
theorem add_sub_entries (A B : Matrix m n ℝ) (i : m) (j : n) :
    (A+B) i j = A i j + B i j ∧ (A-B) i j = A i j - B i j := ⟨rfl, rfl⟩

theorem scalar_entry (c : ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    (c • A) i j = c * A i j := rfl

theorem transpose_laws (A B : Matrix m n ℝ) (c : ℝ) :
    (A+B)ᵀ = Aᵀ + Bᵀ ∧ (c • A)ᵀ = c • Aᵀ := ⟨rfl, rfl⟩

theorem transpose_products [Fintype n] [Fintype p] (A : Matrix m n ℝ)
    (B : Matrix n p ℝ) (D : Matrix p q ℝ) :
    (A*B)ᵀ = Bᵀ*Aᵀ ∧ (A*B*D)ᵀ = Dᵀ*Bᵀ*Aᵀ := by
  rw [transpose_mul, transpose_mul, transpose_mul, Matrix.mul_assoc]
  exact ⟨rfl, rfl⟩

/- 9.4–9.5. -/
theorem gram_symmetric [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (Aᵀ*A)ᵀ = Aᵀ*A ∧ (A*Aᵀ)ᵀ = A*Aᵀ := by simp [transpose_mul]

theorem symmetric_laws [Fintype n] (A B : Matrix n n ℝ) (ha : Aᵀ = A)
    (hb : Bᵀ = B) (c : ℝ) :
    (A+B)ᵀ = A+B ∧ (c • A)ᵀ = c • A ∧ ((A*B)ᵀ = A*B ↔ A*B = B*A) := by
  simp [transpose_add, transpose_smul, transpose_mul, ha, hb, eq_comm]

theorem symmetric_noncommuting :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = A ∧ Bᵀ = B ∧ A*B ≠ B*A ∧ (A*B)ᵀ ≠ A*B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have ha : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hb : Bᵀ = B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h : A*B ≠ B*A := by
    intro e
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) e
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at hh
  exact ⟨A, B, ha, hb, h, mt (symmetric_laws A B ha hb 1).2.2.mp h⟩

theorem product_entry [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (i : m) (j : p) :
    (A*B) i j = ∑ k, A i k * B k j := Matrix.mul_apply

variable [Fintype n]

theorem trace_laws (A B : Matrix n n ℝ) (c : ℝ) :
    (A+B).trace = A.trace + B.trace ∧ (c • A).trace = c*A.trace ∧ Aᵀ.trace = A.trace :=
  ⟨trace_add A B, trace_smul c A, trace_transpose A⟩

theorem trace_cycle_three [Fintype m] [Fintype p] (A : Matrix m n ℝ)
    (B : Matrix n p ℝ) (D : Matrix p m ℝ) :
    (A*B*D).trace = (B*D*A).trace ∧ (B*D*A).trace = (D*A*B).trace :=
  ⟨(trace_mul_cycle B D A).symm, (trace_mul_cycle D A B).symm⟩

theorem trace_not_arbitrary :
    ∃ A B D : Matrix (Fin 2) (Fin 2) ℝ, (A*B*D).trace ≠ (A*D*B).trace := by
  refine ⟨!![1,0;0,0], !![0,1;0,0], !![0,0;1,0], ?_⟩
  norm_num [trace, Matrix.mul_apply, Fin.sum_univ_two]

theorem rank_bounds [Fintype m] (A : Matrix m n ℝ) :
    A.rank ≤ min (Fintype.card m) (Fintype.card n) ∧ A.rank = Aᵀ.rank :=
  ⟨le_min A.rank_le_card_height A.rank_le_card_width, A.rank_transpose.symm⟩

theorem rank_nullity [Fintype m] (A : Matrix m n ℝ) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card n - A.rank := by
  have e := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_pi] at e
  omega

/- SciCompR 10.1–10.7. -/
theorem inv_two (a b c d : ℝ) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (1/(a*d-b*c)) • !![d,-b;-c,a] := by
  rw [inv_def, Ring.inverse_eq_inv, one_div, det_fin_two, adjugate_fin_two]
  rfl

variable [DecidableEq n]

theorem inverse_laws (A B D : Matrix n n ℝ) (c : ℝ) (hc : c ≠ 0) (ha : A.det ≠ 0) :
    (A*B)⁻¹ = B⁻¹*A⁻¹ ∧ (A*B*D)⁻¹ = D⁻¹*B⁻¹*A⁻¹ ∧
    (c • A)⁻¹ = (1/c) • A⁻¹ ∧ A⁻¹ᵀ = Aᵀ⁻¹ := by
  let _ := (isUnit_iff_ne_zero.mpr hc).invertible
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.inv_smul A c
    (isUnit_iff_ne_zero.mpr ha), invOf_eq_inv, one_div, transpose_nonsing_inv]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem nonsingular_iff (A : Matrix n n ℝ) :
    (A.det ≠ 0 ↔ A.rank = Fintype.card n) ∧ (A.det ≠ 0 ↔ A.mulVecLin.ker = ⊥) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_isUnit,
    LinearMap.ker_eq_bot]
  exact ⟨Iff.rfl, Matrix.mulVec_injective_iff_isUnit.symm⟩

theorem singular_defect (A : Matrix n n ℝ) (h : A.det = 0) :
    A.rank < Fintype.card n ∧ ∃ x, x ≠ 0 ∧ A *ᵥ x = 0 :=
  ⟨lt_of_le_of_ne A.rank_le_card_width (fun e => (nonsingular_iff A).1.mpr e h),
    Matrix.exists_mulVec_eq_zero_iff.mpr h⟩

theorem determinant_columns (A : Matrix n n ℝ) {i j : n} (h : i ≠ j) (c : ℝ) :
    (A.submatrix id (Equiv.swap i j)).det = - A.det ∧
    ((∀ k, A k i = A k j) → A.det = 0) ∧
    (A.updateCol i (fun k => A k i + c * A k j)).det = A.det := by
  refine ⟨?_, fun e => det_zero_of_column_eq h e, det_updateCol_add_smul_self A h c⟩
  rw [det_permute', Equiv.Perm.sign_swap h]; simp

theorem determinant_laws (A B : Matrix n n ℝ) (c : ℝ) (d : n → ℝ) :
    (diagonal d).det = ∏ i, d i ∧ A⁻¹.det = 1/A.det ∧
    (1 : Matrix n n ℝ).det = 1 ∧ (c • A).det = c^(Fintype.card n)*A.det ∧
    Aᵀ.det = A.det ∧ (A*B).det = A.det*B.det := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv, one_div]
  exact ⟨det_diagonal, rfl, det_one, det_smul A c, det_transpose A, det_mul A B⟩

theorem cramer_formula (A : Matrix n n ℝ) (x b : n → ℝ) (ha : A.det ≠ 0)
    (h : A *ᵥ x = b) (j : n) : x j = (A.updateCol j b).det / A.det := by
  have u := isUnit_iff_ne_zero.mpr ha
  have e := A.det_smul_inv_mulVec_eq_cramer b u
  have ex : A⁻¹ *ᵥ b = x := by rw [← h, mulVec_mulVec, nonsing_inv_mul A u, one_mulVec]
  rw [ex] at e
  rw [eq_div_iff ha, mul_comm, ← cramer_apply, ← e]
  rfl

theorem diagonal_powers (d : n → ℝ) (k : ℕ) :
    (diagonal d)^k = diagonal (fun i => d i ^ k) := diagonal_pow d k

theorem spectral_invariants (V : Matrix n n ℝ) (hv : V.det ≠ 0) (d : n → ℝ) :
    (V * diagonal d * V⁻¹).det = ∏ i, d i ∧
    (V * diagonal d * V⁻¹).trace = ∑ i, d i := by
  constructor
  · rw [det_mul, det_mul, det_diagonal, det_nonsing_inv, Ring.inverse_eq_inv]
    field_simp
  · rw [trace_mul_cycle, nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hv), one_mul, trace_diagonal]

theorem spectral_powers (V : Matrix n n ℝ) (hv : V.det ≠ 0) (d : n → ℝ) (k : ℕ) :
    (V * diagonal d * V⁻¹)^k = V * diagonal (fun i => d i^k) * V⁻¹ := by
  rw [← diagonal_powers]
  induction k with
  | zero => simp [mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hv)]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left V _ (isUnit_iff_ne_zero.mpr hv)]

theorem triangular_laws [LinearOrder m] [Fintype m] (A : Matrix m m ℝ) :
    (A.IsUpperTriangular → A.det = ∏ i, A i i) ∧
    (A.IsLowerTriangular → A.det = ∏ i, A i i) ∧
    (A.det ≠ 0 → (A.IsUpperTriangular → A⁻¹.IsUpperTriangular) ∧
      (A.IsLowerTriangular → A⁻¹.IsLowerTriangular)) := by
  refine ⟨fun h => det_of_isUpperTriangular h, fun h => A.det_of_isLowerTriangular h, fun ha => ?_⟩
  let _ := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr ha)
  exact ⟨fun h => blockTriangular_inv_of_blockTriangular h,
    fun h => blockTriangular_inv_of_blockTriangular h⟩

end Series
end
end
