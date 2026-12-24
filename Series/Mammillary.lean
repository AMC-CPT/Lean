module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- PKwR 8.2. The central index is none and peripheral j is some j.
    D(s) is the determinant of this matrix sI − A. -/
def mammillary (a : ℝ) (b c : ι → ℝ) (s : ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun i j => match i, j with
    | none, none => s + a + ∑ k, (b k : ℂ)
    | none, some k => -(c k : ℂ)
    | some k, none => -(b k : ℂ)
    | some k, some l => if k = l then s + c k else 0

omit [DecidableEq ι] in
/-- Divide by the nonzero central coordinate. The fluxes constrain the sign of Im(s). -/
theorem flux_negative {a : ℝ} {b c : ι → ℝ} {s : ℂ} {z : ι → ℂ}
    (ha : 0 < a) (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j)
    (h : s + a + ∑ j, (b j : ℂ) = ∑ j, (c j : ℂ) * z j)
    (hz : ∀ j, (s + c j) * z j = (b j : ℂ)) :
    s.im = 0 ∧ s.re < 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im] at hr hi
  have re (j : ι) : (s.re + c j)*(z j).re - s.im*(z j).im = b j := by
    simpa [Complex.mul_re] using congrArg Complex.re (hz j)
  have im (j : ι) : (s.re + c j)*(z j).im + s.im*(z j).re = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im (hz j)
  have hsign (j : ι) : s.im * (c j * (z j).im) ≤ 0 := by
    have haux : b j * (s.im * (z j).im) =
        -(s.im^2 * ((z j).re^2 + (z j).im^2)) := by
      linear_combination -s.im * (z j).im * re j + s.im * (z j).re * im j
    have hh : s.im * (z j).im ≤ 0 :=
      nonpos_of_mul_nonpos_right (haux.trans_le (neg_nonpos.mpr (by positivity))) (hb j)
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (hc j).le hh
  have sq : s.im * s.im ≤ 0 := by
    calc
      _ = s.im * ∑ j, c j * (z j).im := congrArg (s.im * ·) hi
      _ ≤ 0 := by rw [Finset.mul_sum]; exact Finset.sum_nonpos fun j _ => hsign j
  have h0 : s.im = 0 := by nlinarith
  refine ⟨h0, ?_⟩
  by_contra! hpos
  have hle (j : ι) : c j * (z j).re ≤ b j := by
    have e := re j
    rw [h0, zero_mul, sub_zero] at e
    have hp : 0 < s.re + c j := add_pos_of_nonneg_of_pos hpos (hc j)
    have hu : 0 < (z j).re := pos_of_mul_pos_right (e.trans_gt (hb j)) hp.le
    nlinarith
  linarith [Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle j)]

/-- Includes repeated return rates and roots at poles of the reduced rational equation. -/
theorem mammillary_roots {a : ℝ} {b c : ι → ℝ} {s : ℂ}
    (ha : 0 < a) (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j)
    (hd : (mammillary a b c s).det = 0) : s.im = 0 ∧ s.re < 0 := by
  obtain ⟨x, hx, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have row (j : ι) : (s + c j) * x (some j) = b j * x none := by
    have e := congrFun h (some j)
    simp [mulVec, dotProduct, Fintype.sum_option, mammillary, ite_mul] at e
    linear_combination e
  by_cases h0 : x none = 0
  · have hne : ∃ j, x (some j) ≠ 0 := by
      by_contra! he
      apply hx; ext i; cases i <;> simp [he, h0]
    obtain ⟨j, hj⟩ := hne
    have e := row j
    rw [h0, mul_zero] at e
    have hs := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_right hj)
    rw [hs]
    simp [hc j]
  · have e := congrFun h none
    simp [mulVec, dotProduct, Fintype.sum_option, mammillary, Finset.sum_neg_distrib] at e
    apply flux_negative (z := fun j => x (some j) / x none) ha hb hc
    · simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, eq_div_iff h0]
      linear_combination e
    · intro j
      rw [← mul_div_assoc, row, mul_div_cancel_right₀ _ h0]

end Series
end
end
