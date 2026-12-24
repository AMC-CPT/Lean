module

public import Series.PMx
public import Series.PK

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory

/- PMx 8.4, 8.9–8.10. -/
theorem marginal_likelihood {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : Ω → ℝ} (hp : Measurable p) (h : ∀ x, 0 ≤ p x) (L : Ω → ℝ) :
    (∫ x, L x ∂μ.withDensity (fun x => ENNReal.ofReal (p x))) =
    ∫ x, L x * p x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (h x),smul_eq_mul,mul_comm])

/-- Exclude zero relative error, whose real logarithm is undefined in the model. -/
theorem significant_digits {x y : ℝ} (hx : x ≠ 0) (hne : y ≠ x) (d : ℝ) :
    d ≤ -logb 10 |(y-x)/x| ↔ |y-x| ≤ (10:ℝ)^(-d)*|x| := by
  have he := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne) hx)
  rw [le_neg, logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 10) he, abs_div,
    div_le_iff₀ (abs_pos.mpr hx)]

theorem iteration_digits {x y c : ℝ} (hc : c ≠ 0) :
    -logb 10 |(c*x-c*y)/(c*x)| = -logb 10 |(x-y)/x| := by
  rw [← mul_sub, mul_div_mul_left _ _ hc]

/- PMx 11.2 and 24.1. -/
theorem shrinkage_limits {s ω : ℝ} (hs : 0 ≤ s) (hw : 0 < ω) :
    1-s/ω ≤ 1 ∧ (0 ≤ 1-s/ω ↔ s ≤ ω) ∧
    (1-s/ω = 1 ↔ s = 0) ∧ (1-s/ω = 0 ↔ s = ω) := by
  have hp := div_nonneg hs hw.le
  refine ⟨by linarith, by rw [sub_nonneg, div_le_one hw], ?_, ?_⟩
  · rw [sub_eq_self, div_eq_zero_iff]; simp [hw.ne']
  · rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hw.ne']

theorem shrinkage_scale {c : ℝ} (hc : 0 < c) (s ω : ℝ) :
    1-(c*s)/(c*ω) = 1-s/ω := by rw [mul_div_mul_left _ _ hc.ne']

theorem residual_shrinkage {v : ℝ} (hv : 0 ≤ v) :
    (1-√v < 0 ↔ 1 < v) ∧ (1-√v = 0 ↔ v = 1) := by
  have h := Real.sq_sqrt hv
  have h' := Real.sqrt_nonneg v
  constructor <;> constructor <;> intro he <;> nlinarith

/- PMx 16.2, 17.1 and 17.2. -/
theorem mixture_responsibilities {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : p < 1) :
    let L := p*a+(1-p)*b
    let r := p*a/L
    0 < r ∧ r < 1 ∧ 1-r = (1-p)*b/L ∧
      log (r/(1-r)) = log (p/(1-p))+log (a/b) := by
  intro L r
  have hq' := sub_pos.mpr hq
  have hl : 0 < L := by unfold L; positivity
  have he : 1-r = (1-p)*b/L := by
    unfold r; field_simp; unfold L; ring
  refine ⟨div_pos (by positivity) hl, sub_pos.mp (by rw [he]; positivity),he,?_⟩
  rw [he, ← log_mul (by positivity) (by positivity)]
  congr 1; unfold r; field_simp

theorem nrs_initial (L P E K k : ℝ) :
    10/(1+exp (-(L-P*(1-decay k 0)-E*0/(K+0)))) = 10/(1+exp (-L)) := by
  simp [decay]

theorem nrs_monotone {x y : ℝ} (h : x < y) :
    10/(1+exp (-x)) < 10/(1+exp (-y)) :=
  div_lt_div_of_pos_left (by norm_num) (by positivity)
    (by gcongr)

theorem ordinal_categories {A B : ℝ} (h : B < A) (E : ℝ) :
    let p := 1/(1+exp (-(A-E)))
    let q := 1/(1+exp (-(B-E)))
    0 < 1-p ∧ 0 < p-q ∧ 0 < q ∧ (1-p)+(p-q)+q = 1 := by
  intro p q
  refine ⟨sub_pos.mpr ?_, sub_pos.mpr ?_, by unfold q; positivity, by ring⟩
  · unfold p; rw [div_lt_one (by positivity)]; linarith [exp_pos (-(A-E))]
  · exact logistic_order h E

theorem logit_recovery (x : ℝ) :
    let p := 1/(1+exp (-x))
    log (p/(1-p)) = x := by
  intro p
  have h : 1-p = exp (-x)/(1+exp (-x)) := by unfold p; field_simp; ring
  rw [h, show p/(exp (-x)/(1+exp (-x))) = (exp (-x))⁻¹ by unfold p; field_simp]
  rw [log_inv, log_exp, neg_neg]

/- PMx 18.1 and 20.1–20.2. -/
theorem turnover_constant {K k C : ℝ} (hk : 0 < k) (hK : 0 < K) (hc : 0 ≤ C) (I X t : ℝ) :
    let ss := I/k * (K/(K+C))
    let y := fun u => ss + (X-ss)*decay k u
    y 0 = X ∧ HasDerivAt y (input I K (fun _ => C) t - k*y t) t := by
  intro ss y
  refine ⟨by simp [y,decay],?_⟩
  convert (((decay_deriv k t).const_mul (X-ss)).const_add ss) using 1
  unfold input y ss; field_simp; ring

theorem constant_hazard (h t : ℝ) : survival (fun _ => h) t = decay h t := by
  simp [survival, decay, mul_comm]

theorem survival_ratio {h : ℝ → ℝ} (hc : Continuous h) (s t : ℝ) :
    survival h t / survival h s = exp (-(∫ x in s..t, h x)) := by
  rw [survival,survival,← exp_sub, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)]
  congr 1; ring

theorem event_probability {h : ℝ → ℝ} (hc : Continuous h) (hp : ∀ x, 0 ≤ h x)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..t, h u*survival h u) = 1-survival h t := by
  have d (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) t) :
      HasDerivAt (fun x => -survival h x) (h u*survival h u) u := by
    rw [Set.uIcc_of_le ht] at hu
    convert (survival_model hc hp hu.1).2.2.2.neg using 1
    ring
  have hs : Continuous (survival h) := continuous_iff_continuousAt.mpr
    (fun u => (ftc_derivative hc 0 u).neg.exp.continuousAt)
  rw [ftc_eval (f := fun u => h u*survival h u) (hc.mul hs).continuousOn d, (survival_model hc hp ht).1]
  ring

/-- PMx 21.1. Strict maturation bounds relative to the weight-scaled reference. -/
theorem maturation_bounds {CL W K age : ℝ} (hc : 0 < CL) (hw : 0 < W)
    (hk : 0 < K) (ha : 0 < age) (H : ℝ) :
    let adult := CL*(W/70)^(0.75:ℝ)
    let c := adult * (age^H/(K^H+age^H))
    0 < c ∧ c < adult := by
  intro adult c
  have h : 0 < adult := by unfold adult; positivity
  have h₁ := rpow_pos_of_pos hk H
  have h₂ := rpow_pos_of_pos ha H
  have e : age^H/(K^H+age^H) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨by unfold c; positivity, mul_lt_of_lt_one_right h e⟩

end Series
end
end
