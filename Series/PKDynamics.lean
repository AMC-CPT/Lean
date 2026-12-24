module

public import Series.PK

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory

/- PKwR 2.1 and 2.3. -/
theorem time_to_fraction {k f : ℝ} (hk : 0 < k) (hf : 0 < f) (t : ℝ) :
    decay k t = f ↔ t = -log f / k := by
  have h : exp (-k*t) = f ↔ -k*t = log f := by
    constructor
    · intro h; rw [← h, log_exp]
    · intro h; rw [h, exp_log hf]
  rw [decay, h, eq_div_iff hk.ne']
  constructor <;> intro h <;> linarith

theorem log_bolus {A : ℝ} (ha : 0 < A) (k t : ℝ) :
    log (A * decay k t) = log A - k*t := by
  rw [decay, log_mul ha.ne' (exp_pos _).ne', log_exp]; ring

theorem integrating_factor {y : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt y v t) (k : ℝ) :
    HasDerivAt (fun u => exp (k*u) * y u) (exp (k*t)*v + k*exp (k*t)*y t) t := by
  convert (((hasDerivAt_id' t).const_mul k).exp.mul h) using 1
  ring

/-- Strict global maximum from the derivative pointing towards c. -/
theorem peak_of_slope {f g : ℝ → ℝ} {c : ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hs : ∀ x, x ≠ c → 0 < (c-x)*g x) {t : ℝ} (ht : t ≠ c) : f t < f c := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  rcases lt_or_gt_of_ne ht with h | h
  · obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hd x)
    have hg := pos_of_mul_pos_right (hs x hx.2.ne) (sub_pos.mpr hx.2).le
    rw [he] at hg
    rw [lt_div_iff₀ (sub_pos.mpr h), zero_mul] at hg
    exact sub_pos.mp hg
  · obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hd x)
    have hg : g x < 0 := by
      by_contra! hn
      exact (hs x hx.1.ne').not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1.le) hn)
    rw [he, div_neg_iff] at hg
    exact sub_neg.mp (hg.resolve_left (fun e => (sub_pos.mpr h).not_ge e.2.le)).1

/-- PKwR 7.6. Either order of the two positive rates is allowed. -/
theorem bateman_global_peak {ka ke A : ℝ} (ha : 0 < ka) (he : 0 < ke)
    (hne : ka ≠ ke) (hA : 0 < A) :
    let c := log (ka/ke)/(ka-ke)
    0 < c ∧ oral A ka ke c = A * decay ke c ∧
      ∀ t : ℝ, t ≠ c → oral A ka ke t < oral A ka ke c := by
  let c := log (ka/ke)/(ka-ke)
  obtain ⟨hc,hv,_⟩ := peak_stationary ha he hne A
  refine ⟨hc,hv,fun t ht => peak_of_slope (fun x => (bateman_solution A ka ke x hne).2) ?_ ht⟩
  intro x hx
  have hn := sub_ne_zero.mpr hne
  let u := (ka-ke)*(c-x)
  have hu : u ≠ 0 := mul_ne_zero hn (sub_ne_zero.mpr hx.symm)
  have hp : 0 < u * (exp u - 1) := by
    rcases lt_or_gt_of_ne hu with h | h
    · exact mul_pos_of_neg_of_neg h (sub_neg.mpr (exp_lt_one_iff.mpr h))
    · exact mul_pos h (sub_pos.mpr (one_lt_exp_iff.mpr h))
  have e : exp u * decay ke x = (ka/ke) * decay ka x := by
    unfold decay
    rw [← exp_add, show u + -ke*x = log (ka/ke) + -ka*x by
      unfold u c; field_simp; ring, exp_add, exp_log (div_pos ha he)]
  have eq : ka * (A * decay ka x) - ke * oral A ka ke x =
      A * ka * ke * decay ke x * (exp u - 1) / (ka-ke) := by
    rw [oral]
    field_simp
    field_simp at e
    linear_combination -e
  change 0 < (c - x) * _
  rw [eq, show (c-x)*(A*ka*ke*decay ke x*(exp u-1)/(ka-ke)) =
      A*ka*ke*decay ke x*(u*(exp u-1))/(ka-ke)^2 by unfold u; field_simp]
  exact div_pos (mul_pos (mul_pos (by positivity) (exp_pos _)) hp) (sq_pos_of_ne_zero hn)

/-- The removable case of PKwR 7.6 and 8.8. -/
theorem equal_rate_peak {A k : ℝ} (ha : 0 < A) (hk : 0 < k) :
    oralEqual A k (1/k) = A * exp (-1) ∧
    ∀ t : ℝ, t ≠ 1/k → oralEqual A k t < oralEqual A k (1/k) := by
  constructor
  · unfold oralEqual decay
    rw [show -k * (1/k) = -1 by field_simp]
    field_simp
  · intro t ht
    refine peak_of_slope (fun x => (bateman_equal A k x).2) ?_ ht
    intro x hx
    rw [oralEqual, show (1/k - x)*(k*(A*decay k x) - k*(A*k*x*decay k x)) =
        A * k^2 * decay k x * (1/k-x)^2 by field_simp]
    exact mul_pos (mul_pos (by positivity) (exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm))

end Series
end
end
