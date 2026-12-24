module

public import Series.Calculus

@[expose] public section
noncomputable section
namespace Series

open ProbabilityTheory MeasureTheory Real

/- SciCompR 7.4. Multiplication by the binomial likelihood kernel
   updates the two shape parameters by the counts of successes and failures. -/
variable {a b : ℝ}

theorem beta_update (ha : 0 < a) (hb : 0 < b) (k m : ℕ) (x : ℝ) :
    betaPDFReal a b x * (x^k * (1-x)^m) =
    (beta (a+k) (b+m) / beta a b) * betaPDFReal (a+k) (b+m) x := by
  have h := beta_pos ha hb
  have h' := beta_pos (α := a+k) (by positivity) (by positivity : 0 < b+m)
  by_cases hp : 0 < x ∧ x < 1
  · simp only [betaPDFReal, ite_eq_left hp]
    rw [show a+(k:ℝ)-1 = a-1+k by ring, show b+(m:ℝ)-1 = b-1+m by ring,
      rpow_add hp.1, rpow_add (sub_pos.mpr hp.2), rpow_natCast, rpow_natCast]
    field_simp
  · simp [betaPDFReal, hp]

theorem beta_density (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure a b) = ∫ x, betaPDFReal a b x * f x := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, betaPDF a b x < ⊤ := Filter.Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp : 0 ≤ betaPDFReal a b x := by
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 ha hb).le
    · simp [betaPDFReal, h]
  exact congrArg (· * f x) (ENNReal.toReal_ofReal hp)

theorem beta_raw_moment (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (∫ x, x^k ∂betaMeasure a b) = beta (a+k) b / beta a b := by
  have ha' : 0 < a+k := by positivity
  let _ := isProbabilityMeasureBeta ha' hb
  have he := beta_density ha' hb (fun _ => 1)
  simp at he
  have e (x : ℝ) : betaPDFReal a b x * x^k =
      beta (a+k) b / beta a b * betaPDFReal (a+k) b x := by
    simpa using beta_update ha hb k 0 x
  rw [beta_density ha hb]
  simp_rw [e]
  rw [integral_const_mul, ← he, mul_one]

theorem beta_moments (ha : 0 < a) (hb : 0 < b) :
    (∫ x, x ∂betaMeasure a b) = a/(a+b) ∧
    variance id (betaMeasure a b) = a*b/((a+b)^2*(a+b+1)) := by
  let _ := isProbabilityMeasureBeta ha hb
  have hga := Gamma_pos_of_pos ha
  have hgb := Gamma_pos_of_pos hb
  have hc := add_pos ha hb
  have hgc := Gamma_pos_of_pos hc
  have e : (∫ x, x ∂betaMeasure a b) = a/(a+b) := by
    have h := beta_raw_moment ha hb 1
    simp only [pow_one, Nat.cast_one, beta, show a+1+b = a+b+1 by ring,
      Gamma_add_one ha.ne', Gamma_add_one hc.ne'] at h
    rw [h]; field_simp
  have q : (∫ x, x^2 ∂betaMeasure a b) = a*(a+1)/((a+b)*(a+b+1)) := by
    rw [beta_raw_moment ha hb, Nat.cast_ofNat]
    unfold beta
    rw [show a+2+b = a+b+2 by ring, (gamma_recurrence ha).2, (gamma_recurrence hc).2]
    field_simp
  have hi : Integrable (fun x => x^2) (betaMeasure a b) := by
    by_contra hn
    exact (show (0:ℝ) < a*(a+1)/((a+b)*(a+b+1)) by positivity).ne
      ((integral_undef hn).symm.trans q)
  have hm : MemLp id 2 (betaMeasure a b) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi
  refine ⟨e, ?_⟩
  rw [variance_eq_sub hm]
  change (∫ x, x^2 ∂betaMeasure a b) - (∫ x, x ∂betaMeasure a b)^2 = _
  rw [q,e]; field_simp; ring

end Series
end
end
