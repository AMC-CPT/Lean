module

public import Series.Calculus

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory

/- PKwR 2.1–2.3, 5.1–5.2, 7.2–7.3, 9.2. -/
def decay (k t : ℝ) := exp (-k*t)

theorem decay_deriv (k t : ℝ) :
    HasDerivAt (decay k) (-k * decay k t) t := by
  unfold decay
  simpa [mul_comm] using (((hasDerivAt_id' t).const_mul (-k)).exp)

theorem bolus_solution (D k t : ℝ) :
    D * decay k 0 = D ∧ HasDerivAt (fun x => D * decay k x) (-k*(D*decay k t)) t := by
  refine ⟨by simp [decay], ?_⟩
  convert (decay_deriv k t).const_mul D using 1; ring

theorem bolus_unique {y : ℝ → ℝ} (k t : ℝ)
    (hy : ∀ u ∈ Set.uIcc 0 t, HasDerivAt y (-k*y u) u) :
    y t = y 0 * decay k t := by
  have e := forced_unique (f := fun _ => 0) (y := y) (-k) 0 t continuous_const
    (fun u hu => by simpa using hy u hu)
  simpa [forced, decay, mul_comm] using e

theorem half_life {k : ℝ} (h : 0 < k) (t : ℝ) :
    decay k t = 1/2 ↔ t = log 2 / k := by
  have e : exp (-log 2) = 1/2 := by rw [exp_neg, exp_log (by norm_num), one_div]
  unfold decay
  rw [← e, Real.exp_injective.eq_iff, eq_div_iff h.ne']
  constructor <;> intro H <;> linarith

theorem half_life_rounding :
    0.0001471803 < log 2 - 0.693 ∧ log 2 - 0.693 < 0.0001471808 :=
  ⟨by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

theorem clearance_half_life {CL V : ℝ} (hc : 0 < CL) (hv : 0 < V) :
    log 2 / (CL/V) = V*log 2 / CL := by field_simp

theorem auc_tail {k : ℝ} (hk : 0 < k) (C t : ℝ) :
    (∫ u in Set.Ioi t, C * decay k u) = C * decay k t / k := by
  unfold decay
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]; ring

/-- PKwR 2.5 and 9.1. Interpolate on log concentration between endpoints. -/
theorem exponential_trapezoid {A B T : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hne : A ≠ B) (ht : 0 < T) :
    (∫ t in (0:ℝ)..T, A * exp (-(log (A/B)/T)*t)) = (A-B)/log (A/B)*T := by
  let k := log (A/B)/T
  have hlog : log (A/B) ≠ 0 := by
    intro h
    have e := exp_log (div_pos ha hb)
    rw [h, exp_zero] at e
    exact hne ((div_eq_one_iff_eq hb.ne').mp e.symm)
  have hk : k ≠ 0 := div_ne_zero hlog ht.ne'
  have d (u : ℝ) : HasDerivAt (fun x => (-A/k)*decay k x) (A*decay k u) u := by
    convert (decay_deriv k u).const_mul (-A/k) using 1; field_simp
  have e : decay k T = B/A := by
    unfold decay k
    rw [neg_mul, div_mul_cancel₀ _ ht.ne', exp_neg, exp_log (div_pos ha hb), inv_div]
  change (∫ t in (0:ℝ)..T, A * decay k t) = _
  rw [ftc_eval (f := fun u => A*decay k u) (by unfold decay; fun_prop) (fun u _ => d u), e]
  simp only [decay, mul_zero, Real.exp_zero, mul_one, k]
  field_simp; ring

/- PKwR 7.4–7.6, 8.8. CTDA 16.1 and PMx 8.1/8.6 use A = Dose. -/
def oral (A ka ke t : ℝ) := A * ka / (ka - ke) * (decay ke t - decay ka t)
def oralEqual (A k t : ℝ) := A * k * t * decay k t

theorem bateman_solution (A ka ke t : ℝ) (h : ka ≠ ke) :
    oral A ka ke 0 = 0 ∧ HasDerivAt (oral A ka ke)
      (ka*(A*decay ka t) - ke*oral A ka ke t) t := by
  refine ⟨by simp [oral, decay], ?_⟩
  have hne := sub_ne_zero.mpr h
  unfold oral
  convert ((decay_deriv ke t).sub (decay_deriv ka t)).const_mul (A*ka/(ka-ke)) using 1
  field_simp; ring

theorem bateman_equal (A k t : ℝ) :
    oralEqual A k 0 = 0 ∧ HasDerivAt (oralEqual A k)
      (k*(A*decay k t) - k*oralEqual A k t) t := by
  refine ⟨by simp [oralEqual], ?_⟩
  unfold oralEqual
  convert (((hasDerivAt_id' t).const_mul (A*k)).mul (decay_deriv k t)) using 1
  ring

theorem concentration_parameterization (A ka ke t V : ℝ) :
    oral A ka ke t / V = A/V * (ka/(ka-ke)) * (decay ke t - decay ka t) := by
  unfold oral; ring

theorem infusion_equal (X R A k t : ℝ) (hk : 0 < k) :
    let y := fun u => X*decay k u + R/k*(1-decay k u) + oralEqual A k u
    y 0 = X ∧ HasDerivAt y (R + k*(A*decay k t) - k*y t) t := by
  dsimp only
  refine ⟨by simp [oralEqual, decay], ?_⟩
  convert (((decay_deriv k t).const_mul X).add
    (((decay_deriv k t).const_sub 1).const_mul (R/k))).add (bateman_equal A k t).2 using 1
  field_simp; ring

theorem peak_stationary {ka ke : ℝ} (ha : 0 < ka) (he : 0 < ke) (h : ka ≠ ke) (A : ℝ) :
    let t := log (ka/ke)/(ka-ke)
    0 < t ∧ oral A ka ke t = A*decay ke t ∧ HasDerivAt (oral A ka ke) 0 t := by
  dsimp only
  let t := log (ka/ke)/(ka-ke)
  have hn := sub_ne_zero.mpr h
  have ht : 0 < t := by
    rcases lt_or_gt_of_ne h with hl | hl
    · exact div_pos_of_neg_of_neg (log_neg (div_pos ha he) ((div_lt_one he).mpr hl))
        (sub_neg.mpr hl)
    · exact div_pos (log_pos ((one_lt_div he).mpr hl)) (sub_pos.mpr hl)
  have e : decay ke t / decay ka t = ka/ke := by
    unfold decay
    rw [← exp_sub, show -ke*t - -ka*t = log (ka/ke) by unfold t; field_simp; ring,
      exp_log (div_pos ha he)]
  have h0 : decay ka t ≠ 0 := (Real.exp_pos _).ne'
  have eq := (div_eq_div_iff h0 he.ne').mp e
  have hm : oral A ka ke t = A*decay ke t := by
    unfold oral; field_simp
    linear_combination A * eq
  refine ⟨ht, hm, ?_⟩
  convert (bateman_solution A ka ke t h).2 using 1
  rw [hm]; linear_combination A * eq

/- PKwR 5.6, 5.8, 6.8, 7.10–7.12. -/
theorem steady_state_mm {D C K M : ℝ} (hk : 0 < K) (hc : 0 ≤ C) (hd : D < M) :
    D = M*C/(K+C) ↔ C = K*D/(M-D) := by
  rw [eq_div_iff (by positivity), eq_div_iff (sub_pos.mpr hd).ne']
  constructor <;> intro h <;> nlinarith

theorem power_model {A D a : ℝ} (hA : 0 < A) (hD : 0 < D) (ha : 0 < a) (b : ℝ) :
    A = a * D^b ↔ log A = log a + b * log D := by
  rw [← log_rpow hD, ← log_mul ha.ne' (rpow_pos_of_pos hD b).ne']
  constructor
  · intro e; rw [e]
  · intro e; exact (Real.log_injOn_pos hA (mul_pos ha (rpow_pos_of_pos hD b)) e)

theorem well_stirred {Q v : ℝ} (hq : 0 < Q) (hv : 0 ≤ v) :
    v/(Q+v) = (v/Q)/(1+v/Q) ∧ 0 ≤ v/(Q+v) ∧ v/(Q+v) < 1 := by
  exact ⟨by field_simp, by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem biexponential_inverse {D V α β c : ℝ} (hd : 0 < D) (hv : 0 < V) (h : β < α) :
    let A := D*(α-c)/(V*(α-β))
    let B := D*(c-β)/(V*(α-β))
    A+B = D/V ∧ (A*β+B*α)/(A+B) = c ∧ D/(A+B) = V := by
  intro A B
  have hne := sub_pos.mpr h
  have e : A+B = D/V := by unfold A B; field_simp; ring
  refine ⟨e, ?_, ?_⟩
  · rw [e]; unfold A B; field_simp; ring
  · rw [e]; field_simp

end Series
end
end
