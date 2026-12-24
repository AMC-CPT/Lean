module

public import Mathlib

/-- 표본 크기가 양수이면 표본평균으로부터의 편차의 합은 0이다. -/
public theorem sum_deviations {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i, (x i - (∑ j, x j) / (n : ℝ)) = 0 := by
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ h, sub_self]

#print axioms sum_deviations
