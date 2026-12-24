module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open InnerProductSpace Submodule

/- SciCompR 10.10. Matrices are represented by their columns in E.
   For E = EuclideanSpace ℝ (Fin m), the last equality is A = QR column by column. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem column_expansion (Q : Fin n → E) (j : Fin n) (x : E)
    (hx : x ∈ span ℝ (Q '' Set.Iic j)) :
    ∃ r : Fin n → ℝ, (∀ i, j < i → r i = 0) ∧ x = ∑ i, r i • Q i := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,hk,rfl⟩ := hy
    refine ⟨fun i => if k = i then 1 else 0, ?_, ?_⟩
    · intro i hi
      simp [ne_of_lt (lt_of_le_of_lt (Set.mem_Iic.mp hk) hi)]
    · simp [ite_smul]
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r,hr,er⟩ := hx
    obtain ⟨s,hs,es⟩ := hy
    refine ⟨r+s, fun i hi => by simp [hr i hi, hs i hi], ?_⟩
    simp [er, es, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    obtain ⟨r,hr,er⟩ := hx
    refine ⟨c • r, fun i hi => by simp [hr i hi], ?_⟩
    simp [er, Finset.smul_sum, mul_smul]

theorem thin_qr (A : Fin n → E) (ha : LinearIndependent ℝ A) :
    ∃ (Q : Fin n → E) (R : Matrix (Fin n) (Fin n) ℝ),
      Orthonormal ℝ Q ∧ span ℝ (Set.range Q) = span ℝ (Set.range A) ∧
      R.IsUpperTriangular ∧ ∀ j, A j = ∑ i, R i j • Q i := by
  let Q := gramSchmidtNormed ℝ A
  have he (j : Fin n) : span ℝ (Q '' Set.Iic j) = span ℝ (A '' Set.Iic j) :=
    (span_gramSchmidtNormed (𝕜 := ℝ) A _).trans (span_gramSchmidt_Iic ℝ A j)
  have hc (j : Fin n) : A j ∈ span ℝ (Q '' Set.Iic j) := by
    rw [he]; exact subset_span ⟨j, by simp, rfl⟩
  choose r hr hr' using fun j => column_expansion Q j (A j) (hc j)
  exact ⟨Q, Matrix.of (fun i j => r j i), gramSchmidtNormed_orthonormal ha,
    (span_gramSchmidtNormed_range (𝕜 := ℝ) A).trans (span_gramSchmidt ℝ A),
    fun i j hij => hr j i hij, hr'⟩

end Series
end
end
