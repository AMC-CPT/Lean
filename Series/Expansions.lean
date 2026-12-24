module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open Filter
open scoped ContDiff

/- SciCompR 6.3–6.4. Smoothness alone does not imply analyticity. -/
theorem taylor_on_disk {f : ℂ → ℂ} {r : ℝ} {z c : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hz : z ∈ Metric.ball c r) :
    HasSum (fun n : ℕ => iteratedDeriv n f c / (n.factorial:ℂ) * (z-c)^n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 1
  ext n; simp only [smul_eq_mul]; ring

theorem maclaurin_on_disk {f : ℂ → ℂ} {r : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hz : z ∈ Metric.ball 0 r) :
    HasSum (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial:ℂ) * z^n) (f z) := by
  simpa using taylor_on_disk hf hz

theorem flat_coefficients (n : ℕ) : iteratedDeriv n expNegInvGlue 0 = 0 := by
  have hc : Continuous (iteratedDeriv n expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_iteratedDeriv n (by exact le_rfl)
  have he : Set.Iio (0:ℝ) ⊆ {x | iteratedDeriv n expNegInvGlue x = 0} := by
    intro x hx
    have h : expNegInvGlue =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds (Set.mem_Iio.mp hx)] with y hy
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hy)
    change iteratedDeriv n expNegInvGlue x = 0
    rw [h.iteratedDeriv_eq n]
    simp
  have hcl := closure_minimal he (isClosed_eq hc continuous_const)
  rw [closure_Iio] at hcl
  exact hcl le_rfl

theorem smooth_counterexample {x : ℝ} (hx : 0 < x) :
    ContDiff ℝ ∞ expNegInvGlue ∧
    (∑' n : ℕ, iteratedDeriv n expNegInvGlue 0 / (n.factorial:ℝ) * x^n) ≠ expNegInvGlue x := by
  refine ⟨expNegInvGlue.contDiff, ?_⟩
  simpa [flat_coefficients] using (expNegInvGlue.pos_of_pos hx).ne

/- SciCompR 12.1. x = root + e. q and d denote q(x), q'(x). -/
theorem multiple_derivative {q : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt q d x)
    (root : ℝ) (m : ℕ) :
    HasDerivAt (fun t => (t-root)^(m+1)*q t)
      ((x-root)^m * (((m:ℝ)+1)*q x + (x-root)*d)) x := by
  convert (((hasDerivAt_id' x).sub_const root).pow (m+1)).mul h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ]; ring

def nextError (m : ℕ) (e q d step : ℝ) :=
  e - step * (e^(m+1)*q)/(e^m * ((m+1)*q+e*d))

theorem newton_ratios (m : ℕ) {e q d : ℝ} (he : e ≠ 0) (h : ((m:ℝ)+1)*q+e*d ≠ 0) :
    nextError m e q d 1 / e = 1 - q/(((m:ℝ)+1)*q+e*d) ∧
    nextError m e q d (m+1) / e^2 = d/(((m:ℝ)+1)*q+e*d) := by
  unfold nextError; rw [pow_succ]
  constructor <;> field_simp
  ring

/-- Ratio limits for a converging sequence; m+1 is the multiplicity.
    The modified limit may be zero, so order higher than two is possible. -/
theorem newton_limits (m : ℕ) {e q d : ℕ → ℝ} {a b : ℝ} (ha : a ≠ 0)
    (he : Tendsto e atTop (nhds 0)) (hq : Tendsto q atTop (nhds a))
    (hd : Tendsto d atTop (nhds b)) (hne : ∀ᶠ i in atTop, e i ≠ 0) :
    Tendsto (fun i => nextError m (e i) (q i) (d i) 1 / e i)
      atTop (nhds (1 - 1/((m:ℝ)+1))) ∧
    Tendsto (fun i => nextError m (e i) (q i) (d i) (m+1) / (e i)^2)
      atTop (nhds (b/(((m:ℝ)+1)*a))) := by
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  have hp := mul_ne_zero hm ha
  have ht : Tendsto (fun i => ((m:ℝ)+1)*q i + e i*d i) atTop (nhds (((m:ℝ)+1)*a)) := by
    simpa using ((tendsto_const_nhds (x := (m:ℝ)+1)).mul hq).add (he.mul hd)
  have hv := ht.eventually_ne hp
  constructor
  · rw [show (1:ℝ)/((m:ℝ)+1) = a/(((m:ℝ)+1)*a) by field_simp]
    apply ((tendsto_const_nhds (x := (1:ℝ))).sub (hq.div ht hp)).congr'
    filter_upwards [hne,hv] with i hi hj
    exact (newton_ratios m hi hj).1.symm
  · apply (hd.div ht hp).congr'
    filter_upwards [hne,hv] with i hi hj
    exact (newton_ratios m hi hj).2.symm

end Series
end
end
