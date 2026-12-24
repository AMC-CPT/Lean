module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory Filter

/- SciCompR 5.2. The boundary condition at infinity and integrability
   are necessary to justify integration by parts on the half-line. -/
def lap (s : ℝ) (f : ℝ → ℝ) := ∫ t in Set.Ioi (0:ℝ), exp (-s*t)*f t

theorem laplace_derivative {s : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ici (0:ℝ), HasDerivAt f (d t) t)
    (hf : IntegrableOn (fun t => exp (-s*t)*f t) (Set.Ioi (0:ℝ)) volume)
    (hg : IntegrableOn (fun t => exp (-s*t)*d t) (Set.Ioi (0:ℝ)) volume)
    (hl : Tendsto (fun t => exp (-s*t)*f t) atTop (nhds 0)) :
    lap s d = s*lap s f - f 0 := by
  have h (t : ℝ) (ht : t ∈ Set.Ici (0:ℝ)) :
      HasDerivAt (fun u => exp (-s*u)*f u) (exp (-s*t)*d t - s*(exp (-s*t)*f t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-s)).exp).mul (hd t ht) using 1
    ring
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' h (hg.sub (hf.const_mul s)) hl
  rw [integral_sub hg (hf.const_mul s), integral_const_mul] at e
  simp only [mul_zero, Real.exp_zero, one_mul] at e
  unfold lap; linarith

/- SciCompR 5.3–5.4. Extend the signals by zero before time zero. -/
def causalConv (f g : ℝ → ℝ) (t : ℝ) := ∫ u, f u*g (t-u)

theorem convolution_comm (f g : ℝ → ℝ) (t : ℝ) : causalConv f g t = causalConv g f t := by
  unfold causalConv
  rw [← integral_sub_left_eq_self (fun u => g u * f (t-u)) volume t]
  simp [mul_comm]

theorem causal_integral {f g : ℝ → ℝ} (hf : ∀ t < 0, f t = 0) (hg : ∀ t < 0, g t = 0)
    {t : ℝ} (ht : 0 ≤ t) : causalConv f g t = ∫ u in (0:ℝ)..t, f u*g (t-u) := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  by_cases h : u < 0
  · rw [hf _ h, zero_mul]
  · have h' : t < u := lt_of_not_ge fun e => hu ⟨le_of_not_gt h, e⟩
    rw [hg _ (sub_neg.mpr h'), mul_zero]

theorem laplace_full {f : ℝ → ℝ} (hf : ∀ t < 0, f t = 0) (s : ℝ) :
    lap s f = ∫ t, exp (-s*t)*f t := by
  unfold lap
  rw [← integral_Ici_eq_integral_Ioi]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    by rw [hf t (lt_of_not_ge ht), mul_zero]

theorem laplace_convolution {s : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t < 0, f t = 0) (hg : ∀ t < 0, g t = 0)
    (hF : Integrable (fun t => exp (-s*t)*f t)) (hG : Integrable (fun t => exp (-s*t)*g t)) :
    lap s (causalConv f g) = lap s f * lap s g := by
  let F := fun t => exp (-s*t)*f t
  let G := fun t => exp (-s*t)*g t
  have hzero (t : ℝ) (ht : t < 0) : causalConv f g t = 0 := by
    have he (u : ℝ) : f u*g (t-u) = 0 := by
      by_cases hu : u < 0
      · rw [hf u hu, zero_mul]
      · rw [hg _ (by linarith), mul_zero]
    simp [causalConv, he]
  have he (t : ℝ) : exp (-s*t)*causalConv f g t = ∫ u, F u * G (t-u) := by
    unfold causalConv
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have ep : exp (-s*t) = exp (-s*u)*exp (-s*(t-u)) := by
      rw [← Real.exp_add]; ring_nf
    unfold F G
    rw [ep]; ring
  have h : Integrable (fun z : ℝ × ℝ => F z.1 * G (z.2-z.1)) (volume.prod volume) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hF.mul_prod hG)
  rw [laplace_full hzero, laplace_full hf, laplace_full hg]
  simp_rw [he]
  rw [integral_integral_swap (f := fun t u => F u * G (t-u)) h.swap]
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  exact integral_mul_const _ _

end Series
end
end
