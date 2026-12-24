module

public import Series.TrialDesign

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory

/- CTDA 23.5–23.7. Bernoulli likelihood comparisons determine BOIN cutoffs. -/
def bernLog (t p : ℝ) := t * log p + (1-t)*log (1-p)
def oddsGap (p q : ℝ) := log (q*(1-p)/(p*(1-q)))
def doseBoundary (p q : ℝ) := log ((1-p)/(1-q))/oddsGap p q

theorem strict_bern_log {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) (h : p ≠ q) : bernLog p q < bernLog p p := by
  have u := sub_pos.mpr hp'
  have v := sub_pos.mpr hq'
  have ha := log_lt_sub_one_of_pos (show 0 < q/p by positivity)
    (fun he => h.symm ((div_eq_one_iff_eq hp.ne').mp he))
  have hb := log_le_sub_one_of_pos (show 0 < (1-q)/(1-p) by positivity)
  rw [log_div hq.ne' hp.ne'] at ha
  rw [log_div v.ne' u.ne'] at hb
  unfold bernLog
  have h₁ := mul_lt_mul_of_pos_left ha hp
  have h₂ := mul_le_mul_of_nonneg_left hb u.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at h₁
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ u.ne'] at h₂
  linarith

variable {p q : ℝ}

theorem odds_gap_pos (hp : 0 < p) (h : p < q) (hq : q < 1) : 0 < oddsGap p q := by
  apply Real.log_pos
  exact (one_lt_div (mul_pos hp (sub_pos.mpr hq))).mpr (by linarith)

theorem boundary_difference (hp : 0 < p) (h : p < q) (hq : q < 1) (t : ℝ) :
    bernLog t q - bernLog t p = (t-doseBoundary p q)*oddsGap p q := by
  have h₁ := hp.trans h
  have h₂ := sub_pos.mpr (h.trans hq)
  have h₃ := sub_pos.mpr hq
  rw [doseBoundary,sub_mul,div_mul_cancel₀ _ (odds_gap_pos hp h hq).ne']
  unfold bernLog oddsGap
  rw [log_div (by positivity) (by positivity),log_mul h₁.ne' h₂.ne',
    log_mul hp.ne' h₃.ne',log_div h₂.ne' h₃.ne']
  ring

theorem boundary_between (hp : 0 < p) (h : p < q) (hq : q < 1) :
    p < doseBoundary p q ∧ doseBoundary p q < q := by
  have u := hp.trans h
  have v := h.trans hq
  have e := odds_gap_pos hp h hq
  have a := sub_neg.mpr (strict_bern_log hp v u hq h.ne)
  have b := sub_pos.mpr (strict_bern_log u hq hp v h.ne')
  rw [boundary_difference hp h hq] at a b
  exact ⟨sub_neg.mp (neg_of_mul_neg_left a e.le),
    sub_pos.mp (pos_of_mul_pos_left b e.le)⟩

theorem boundary_decision (hp : 0 < p) (h : p < q) (hq : q < 1) (t : ℝ) :
    (bernLog t q ≤ bernLog t p ↔ t ≤ doseBoundary p q) ∧
    (bernLog t p ≤ bernLog t q ↔ doseBoundary p q ≤ t) := by
  have e := odds_gap_pos hp h hq
  rw [← sub_nonpos,← sub_nonneg (a := bernLog t q) (b := bernLog t p),
    boundary_difference hp h hq]
  constructor
  · rw [← sub_nonpos (a := t) (b := doseBoundary p q)]
    simpa using (show (t-doseBoundary p q)*oddsGap p q ≤ 0*oddsGap p q ↔ t-doseBoundary p q ≤ 0 from mul_le_mul_iff_left₀ e)
  · simpa [sub_nonneg] using (show 0*oddsGap p q ≤ (t-doseBoundary p q)*oddsGap p q ↔ 0 ≤ t-doseBoundary p q from mul_le_mul_iff_left₀ e)

theorem boin_order {r : ℝ} (hp : 0 < p) (hl : p < q) (hu : q < r) (hr : r < 1) :
    p < doseBoundary p q ∧ doseBoundary p q < q ∧
      q < doseBoundary q r ∧ doseBoundary q r < r :=
  ⟨(boundary_between hp hl (hu.trans hr)).1,(boundary_between hp hl (hu.trans hr)).2,
    boundary_between (hp.trans hl) hu hr⟩

theorem predictive_bounds {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (accept : ι → Prop) [DecidablePred accept] :
    0 ≤ ∑ i, (if accept i then w i else 0) ∧
      ∑ i, (if accept i then w i else 0) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by split <;> simp [hw]
  · rw [← hs]
    exact Finset.sum_le_sum fun i _ => by split <;> simp [hw]

end Series
end
end
