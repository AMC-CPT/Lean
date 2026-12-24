module

import Series

open Series ProbabilityTheory MeasureTheory

/- These examples import the public API as a downstream user. -/
example (x : Fin 1 → ℝ) : ∑ i, (x i - (∑ j, x j)/1)^2 = 0 := by simp

example (n : ℕ) (a : ℝ) : ∑ _i : Fin n, (a-a)^2 = 0 := by simp

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (h : MemLp X 2 P) :
    variance (fun ω => 1*X ω + (-1)*X ω + 4) P = 0 := by
  rw [variance_affine_pair h h, covariance_self h.aemeasurable]; ring

example (a : ℝ) (ha : 0 < a) : slow a 0 a = fast a 0 a :=
  (two_comp_roots ha le_rfl ha).2.2.2.2.mpr ⟨rfl, rfl⟩

example : slow 1 1 2 < 1 ∧ 1 < fast 1 1 2 ∧ slow 1 1 2 < 2 ∧ 2 < fast 1 1 2 :=
  two_comp_interlace (by norm_num) (by norm_num) (by norm_num)

example (B : ℕ) : ((0:ℝ)+1)/(B+1) = 1/((B:ℝ)+1) ∧ ((B:ℝ)+1)/(B+1) = 1 := by
  exact ⟨by norm_num, div_self (by positivity)⟩

example : (0 : Matrix (Fin 2) (Fin 2) ℝ).rank < 2 := by simp

example (A k : ℝ) : HasDerivAt (oralEqual A k) (k*A) 0 := by
  simpa [oralEqual, decay] using (bateman_equal A k 0).2

example (B : ℕ) : 1 / ((B:ℝ)+1) ≤ ((B:ℝ)+1)/(B+1) :=
  (permutation_p_bounds (r := B) (B := B) le_rfl).1
