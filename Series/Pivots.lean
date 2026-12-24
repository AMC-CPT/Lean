module

public import Series.Sampling
public import Series.Gamma

@[expose] public section
noncomputable section
namespace Series

open ProbabilityTheory MeasureTheory Real
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- SciCompR 8.3. Marginal of a multivariate Gaussian in Mathlib's law parametrization. -/
theorem gaussian_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hs : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ ι} (hx : HasLaw X (multivariateGaussian μ S) P) (i : ι) :
    HasLaw (fun ω => X ω i) (gaussianReal (μ i) (S i i).toNNReal) P := by
  have h := measurePreserving_eval_multivariateGaussian (μ := μ) (i := i) hs
  have h' : HasLaw (fun x : EuclideanSpace ℝ ι => x i)
      (gaussianReal (μ i) (S i i).toNNReal) (multivariateGaussian μ S) :=
    ⟨h.measurable.aemeasurable, h.map_eq⟩
  exact h'.comp hx

variable [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}

/-- SciCompR 7.7. The mean is independent of the entire vector of residuals. -/
theorem mean_residual_indep (hn : 0 < n) {μ : ℝ} {v : NNReal}
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P) :
    IndepFun (avg X) (fun ω i => X i ω - avg X ω) P := by
  have h i : MemLp (X i) 2 P := (hx i).hasGaussianLaw.memLp (by norm_num)
  have hc i j (hij : i ≠ j) := (hi.indepFun hij).covariance_eq_zero (h i) (h j)
  have hm := avg_moments hn h (fun i => (gaussian_moments (hx i)).1)
    (fun i => (gaussian_moments (hx i)).2) hc
  have hv (i : Fin n) : covariance (avg X) (X i - avg X) P = 0 := by
    rw [covariance_sub_right (avg_memLp h) (h i) (avg_memLp h),
      covariance_self (avg_memLp h).aemeasurable, hm.2]
    have eq : avg X = fun ω => (∑ j, X j) ω / (n:ℝ) := by ext; simp [avg]
    rw [eq, covariance_fun_div_left, covariance_sum_left h (h i),
      Finset.sum_eq_single i (fun j _ hj => hc j i hj) (by simp),
      covariance_self (h i).aemeasurable, (gaussian_moments (hx i)).2, sub_self]
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (∑ i, x i) / (n:ℝ)
      map_add' := by intro x y; simp [Finset.sum_add_distrib, add_div]
      map_smul' := by intro c x; simp [← Finset.mul_sum, mul_div_assoc] }
  let A := L.toContinuousLinearMap
  let M : (Fin n → ℝ) →L[ℝ] ((Unit → ℝ) × (Fin n → ℝ)) :=
    (ContinuousLinearMap.pi (fun _ : Unit => A)).prod
      (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i - A))
  have hp := (hi.hasGaussianLaw (fun i => (hx i).hasGaussianLaw)).map_fun M
  have hxy := HasGaussianLaw.indepFun_of_covariance_eval (P := P)
    (X := fun _ : Unit => avg X) (Y := fun i => X i - avg X) hp (fun _ i => hv i)
  exact hxy.comp (φ := fun f : Unit → ℝ => f ()) (ψ := id) (measurable_pi_apply ()) measurable_id

theorem mean_variance_indep (hn : 2 ≤ n) {μ : ℝ} {v : NNReal}
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P) :
    IndepFun (avg X) (fun ω => rss X ω / ((n:ℝ)-1)) P :=
  (mean_residual_indep (by omega) hx hi).comp (φ := id)
    (ψ := fun x : Fin n → ℝ => (∑ i, (x i)^2)/((n:ℝ)-1)) measurable_id (by fun_prop)

/- SciCompR 7.8–7.9. The laws are defined by independent normal/chi-square
   or chi-square/chi-square ratios. The chi-square premise is explicit. -/
def chi (ν : ℝ) := gammaMeasure (ν/2) (1/2)
def studentLaw (ν : ℝ) :=
  ((gaussianReal 0 1).prod (chi ν)).map (fun p => p.1 / √(p.2 / ν))
def ratioLaw (ν m : ℝ) :=
  ((chi ν).prod (chi m)).map (fun p => (p.1/ν)/(p.2/m))

theorem student_pivot {Z S : Ω → ℝ} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hS : ∀ ω, 0 ≤ S ω) (hz : HasLaw Z (gaussianReal 0 1) P)
    (hu : HasLaw (fun ω => ν * (S ω)^2 / σ^2) (chi ν) P)
    (hi : IndepFun Z (fun ω => ν * (S ω)^2 / σ^2) P) :
    HasLaw (fun ω => σ*Z ω / S ω) (studentLaw ν) P := by
  have h := (indepFun_iff_hasLaw_prodMk_prod hz hu).mp hi
  have e (ω : Ω) : σ*Z ω / S ω = Z ω / √(ν * (S ω)^2 / σ^2 / ν) := by
    rw [show ν * (S ω)^2 / σ^2 / ν = (S ω / σ)^2 by field_simp,
        Real.sqrt_sq (div_nonneg (hS ω) hσ.le), div_div_eq_mul_div]
    ring
  simp_rw [e]
  exact (hasLaw_map (X := fun p : ℝ × ℝ => p.1 / √(p.2/ν)) (by fun_prop)).comp h

theorem f_pivot {X Y : Ω → ℝ} {ν m a b : ℝ} (hn : 0 < ν) (hm : 0 < m)
    (hx : HasLaw (fun ω => ν * X ω / a) (chi ν) P)
    (hy : HasLaw (fun ω => m * Y ω / b) (chi m) P)
    (hi : IndepFun (fun ω => ν * X ω / a) (fun ω => m * Y ω / b) P) :
    HasLaw (fun ω => (X ω / Y ω)*(b / a)) (ratioLaw ν m) P := by
  have h := (indepFun_iff_hasLaw_prodMk_prod hx hy).mp hi
  have e (ω : Ω) : (X ω / Y ω)*(b/a) = (ν*X ω/a/ν)/(m*Y ω/b/m) := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hn.ne', mul_div_assoc,
      mul_div_cancel_left₀ _ hm.ne', div_div_div_comm, div_div_eq_mul_div]
    ring
  simp_rw [e]
  exact (hasLaw_map (X := fun p : ℝ × ℝ => (p.1/ν)/(p.2/m)) (by fun_prop)).comp h

end Series
end
end
