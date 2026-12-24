module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open MeasureTheory Filter Real

/- SciCompR 3.2–3.4. -/
theorem derivative_rules {f g : ℝ → ℝ} {x u v : ℝ}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) (c : ℝ) (h : g x ≠ 0) :
    HasDerivAt (fun t => c*f t) (c*u) x ∧
    HasDerivAt (f+g) (u+v) x ∧ HasDerivAt (f-g) (u-v) x ∧
    HasDerivAt (f*g) (u*g x + f x*v) x ∧
    HasDerivAt (f/g) ((u*g x - f x*v)/(g x)^2) x :=
  ⟨hf.const_mul _, hf.add hg, hf.sub hg, hf.mul hg, hf.div hg h⟩

theorem log_exp_rules {f : ℝ → ℝ} {x u a : ℝ} (hf : HasDerivAt f u x)
    (hx : 0 < f x) (ha : 0 < a) :
    HasDerivAt (fun t => logb a (f t)) (logb a (exp 1) / f x * u) x ∧
    HasDerivAt (fun t => a ^ f t) (u * a ^ f x * log a) x := by
  constructor
  · unfold Real.logb
    rw [Real.log_exp, show 1 / log a / f x * u = u / f x / log a by ring]
    exact (hf.log hx.ne').div_const _
  · rw [show u * a ^ f x * log a = log a * u * a ^ f x by ring]
    exact hf.const_rpow ha

theorem plane_vectors (a b x y k : ℝ) :
    (a,b) + (x,y) = (a+x,b+y) ∧ (a,b) - (x,y) = (a-x,b-y) ∧
    k • (a,b) = (k*a,k*b) ∧ (![a,b] ⬝ᵥ ![x,y]) = a*x+b*y := by
  exact ⟨rfl,rfl,rfl,by simp [dotProduct, Fin.sum_univ_two]⟩

theorem clairaut_C2 {f : (ℝ × ℝ) → ℝ} {x : ℝ × ℝ}
    (h : ContDiffAt ℝ 2 f x) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  h.isSymmSndFDerivAt (by simp) u v

/- SciCompR 4.1–4.3. -/
theorem ftc_eval {f F : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b))
    (h : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f x) x) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt h hf.intervalIntegrable

theorem ftc_derivative {f : ℝ → ℝ} (h : Continuous f) (a x : ℝ) :
    HasDerivAt (fun b => ∫ t in a..b, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

open Polynomial in
theorem polynomial_remainder (p : ℝ[X]) (a : ℝ) :
    p = (X - C a) * (p /ₘ (X - C a)) + C (p.eval a) := by
  rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval, sub_add_cancel]

theorem change_of_variables {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {J : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)}
    (hs : MeasurableSet S) (hd : ∀ x ∈ S, HasFDerivWithinAt F (J x) S x)
    (hi : Set.InjOn F S) (g : ℝ × ℝ → ℝ) :
    (∫ y in F '' S, g y) = ∫ x in S, |(J x).det| * g (F x) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hi g

/- SciCompR 6.2, 6.5–6.7. -/
theorem geometric_series {a x c : ℝ} (ha : a ≠ 0) :
    (Summable (fun n : ℕ => a * (x-c)^n) ↔ |x-c| < 1) ∧
    (|x-c| < 1 → HasSum (fun n : ℕ => a * (x-c)^n) (a/(1-(x-c)))) := by
  constructor
  · rw [summable_mul_left_iff ha, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs]
  · intro h; rw [div_eq_mul_inv]; exact (hasSum_geometric_of_abs_lt_one h).mul_left _

theorem remainder_criterion (u : ℕ → ℝ) (y : ℝ) :
    Tendsto (fun n => y - ∑ i ∈ Finset.range n, u i) atTop (nhds 0) ↔
      Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (nhds y) := by
  constructor
  · intro h
    simpa using (tendsto_const_nhds (x := y)).sub h
  · intro h
    simpa using (tendsto_const_nhds (x := y)).sub h

theorem integral_remainder {f : ℝ → ℝ} {c x : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (↑(n + 1)) f (Set.uIcc c x)) :
    f x - taylorWithinEval f n (Set.uIcc c x) c x =
      ∫ t in c..x, ((x-t)^n / n.factorial)*iteratedDerivWithin (n+1) f (Set.uIcc c x) t :=
  taylor_integral_remainder hf

theorem maclaurin_sine (z : ℂ) :
    HasSum (fun n : ℕ => (-1)^n * z^(2*n+1) / (Nat.factorial (2*n+1) : ℂ))
      (Complex.sin z) := Complex.hasSum_sin z

theorem gamma_recurrence {x : ℝ} (h : 0 < x) :
    Gamma (x+1) = x*Gamma x ∧ Gamma (x+2) = x*(x+1)*Gamma x := by
  refine ⟨Gamma_add_one h.ne', ?_⟩
  rw [show x+2 = x+1+1 by ring, Gamma_add_one (by positivity : x+1 ≠ 0), Gamma_add_one h.ne']
  ring

/- SciCompR 11.1. Integrating factor and converse. -/
def forced (a k y : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  exp (k*(x-a))*y + ∫ t in a..x, exp (k*(x-t))*f t

theorem forced_factor (a k y : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    forced a k y f x =
      exp (k*x)*(exp (-k*a)*y + ∫ t in a..x, exp (-k*t)*f t) := by
  have e (t : ℝ) : exp (k*(x-t))*f t = exp (k*x)*(exp (-k*t)*f t) := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  unfold forced
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, mul_add, ← mul_assoc, ← Real.exp_add]
  ring_nf

theorem forced_solution (a k y : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    forced a k y f a = y ∧ HasDerivAt (forced a k y f) (k*forced a k y f x + f x) x := by
  refine ⟨by simp [forced], ?_⟩
  have h := ftc_derivative (f := fun t => exp (-k*t)*f t) (by fun_prop) a x
  have d := (((hasDerivAt_id' x).const_mul k).exp).mul
    (h.const_add (exp (-k*a)*y))
  rw [show forced a k y f = _ from funext (forced_factor a k y f)]
  convert d using 1
  have e : exp (k*x) * exp (-k*x) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  dsimp
  linear_combination -f x * e

theorem forced_unique {f y : ℝ → ℝ} (k a x : ℝ) (hf : Continuous f)
    (hy : ∀ t ∈ Set.uIcc a x, HasDerivAt y (k*y t+f t) t) :
    y x = forced a k (y a) f x := by
  have d (t : ℝ) (ht : t ∈ Set.uIcc a x) :
      HasDerivAt (fun u => exp (-k*u)*y u) (exp (-k*t)*f t) t := by
    convert (((hasDerivAt_id' t).const_mul (-k)).exp).mul (hy t ht) using 1
    ring
  have h := ftc_eval (f := fun t => exp (-k*t)*f t) (by fun_prop) d
  rw [forced_factor, h, add_sub_cancel, ← mul_assoc, ← Real.exp_add]
  ring_nf; simp

end Series
end
end
