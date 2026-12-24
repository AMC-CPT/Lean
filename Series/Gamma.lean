module

public import Series.Calculus

@[expose] public section
noncomputable section
namespace Series

open Real ProbabilityTheory MeasureTheory

/- SciCompR 7.2. Mathlib's second parameter r is the rate 1/b. -/
variable {a r : ℝ}

theorem gamma_density (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure a r) =
      (r^a/Gamma a) * ∫ x in Set.Ioi 0, x^(a-1)*exp (-(r*x))*f x := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, gammaPDF a r x < ⊤ := Filter.Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm ht, ← integral_Ici_eq_integral_Ioi,
      ← integral_const_mul, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
    simp [gammaPDFReal, hx, mul_assoc]
  · simp [gammaPDFReal, hx]

theorem gamma_raw_moment (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    (∫ x, x^n ∂gammaMeasure a r) = (1/r)^n * (Gamma (a+n) / Gamma a) := by
  have h : 0 < a + n := by positivity
  rw [gamma_density ha hr]
  have eq : (∫ x in Set.Ioi (0:ℝ), x^(a-1)*exp (-(r*x))*x^n) =
      (1/r)^(a+(n:ℝ))*Gamma (a+n) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi h hr]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [show a+(n:ℝ)-1 = a-1+n by ring, rpow_add (Set.mem_Ioi.mp hx), rpow_natCast]
    ring
  rw [eq, rpow_add (by positivity), rpow_natCast, one_div, Real.inv_rpow hr.le]
  have hp := Real.Gamma_pos_of_pos ha
  have hp' := rpow_pos_of_pos hr a
  field_simp

theorem gamma_scale_moments {b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, x ∂gammaMeasure a (1/b)) = a*b ∧ variance id (gammaMeasure a (1/b)) = a*b^2 := by
  have hr := one_div_pos.mpr hb
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  have hg := Gamma_pos_of_pos ha
  have e : (∫ x, x ∂gammaMeasure a (1/b)) = a*b := by
    have h := gamma_raw_moment ha hr 1
    simp only [Nat.cast_one, pow_one, one_div_one_div, Gamma_add_one ha.ne'] at h
    rw [h]; field_simp
  have q : (∫ x, x^2 ∂gammaMeasure a (1/b)) = b^2*(a*(a+1)) := by
    rw [gamma_raw_moment ha hr, Nat.cast_ofNat, one_div_one_div, (gamma_recurrence ha).2]
    field_simp
  have hi : Integrable (fun x => x^2) (gammaMeasure a (1/b)) := by
    by_contra hn
    have hn' := integral_undef hn
    have hn'' : 0 < b^2*(a*(a+1)) := by positivity
    exact hn''.ne (hn'.symm.trans q)
  have hm : MemLp id 2 (gammaMeasure a (1/b)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi
  refine ⟨e, ?_⟩
  rw [variance_eq_sub hm]
  change (∫ x, x^2 ∂gammaMeasure a (1/b)) - (∫ x, x ∂gammaMeasure a (1/b))^2 = _
  rw [q, e]; ring

theorem gamma_scale_mgf {b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t < 1/b) :
    mgf id (gammaMeasure a (1/b)) t = (1-b*t)^(-a) := by
  have hr := one_div_pos.mpr hb
  have hp := sub_pos.mpr ht
  have hq : 0 < 1-b*t := by nlinarith [(lt_div_iff₀ hb).mp ht]
  change (∫ x, exp (t*x) ∂gammaMeasure a (1/b)) = _
  rw [gamma_density ha hr]
  have eq (x : ℝ) : x^(a-1)*exp (-(1/b*x))*exp (t*x) =
      x^(a-1)*exp (-((1/b-t)*x)) := by rw [mul_assoc, ← exp_add]; ring_nf
  simp_rw [eq]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hp, ← mul_assoc,
    div_mul_eq_mul_div, div_mul_cancel₀ _ (Gamma_pos_of_pos ha).ne',
    ← Real.mul_rpow hr.le (by positivity), Real.rpow_neg hq.le, ← Real.inv_rpow hq.le]
  congr 1
  field_simp

/-- 7.3, taking χ²(ν) = Gamma(ν/2, scale 2). -/
theorem chi_square_moments {ν : ℝ} (h : 0 < ν) :
    (∫ x, x ∂gammaMeasure (ν/2) (1/2)) = ν ∧ variance id (gammaMeasure (ν/2) (1/2)) = 2*ν := by
  obtain ⟨e,v⟩ := gamma_scale_moments (a := ν/2) (b := 2) (by positivity) (by norm_num)
  rw [e,v]; constructor <;> ring

end Series
end
end
