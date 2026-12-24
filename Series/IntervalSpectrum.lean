module

public import Series.Calculus
public import Series.LinearAlgebra

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory Matrix

/-- SciCompR 4.1. Restrict to [a,b] before differentiating. At endpoints the
    conclusion is the one-sided derivative, with no assumptions outside [a,b]. -/
theorem ftc_closed_interval {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u => ∫ t in a..u, f t) (f x) (Set.Icc a b) x := by
  have h := hx.1.trans hx.2
  let g := f ∘ fun x => (Set.projIcc a b h x : ℝ)
  have hg : Continuous g :=
    hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun x => (Set.projIcc a b h x).property)
  have e (u : ℝ) (hu : u ∈ Set.Icc a b) : f u = g u := by
    simp [g,Set.projIcc_of_mem h hu]
  have eq (u : ℝ) (hu : u ∈ Set.Icc a b) :
      (∫ t in a..u, f t) = ∫ t in a..u, g t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu.1]
    exact fun t ht => e t ⟨ht.1,ht.2.trans hu.2⟩
  rw [e x hx]
  exact (ftc_derivative hg a x).hasDerivWithinAt.congr eq (eq x hx)

theorem ftc_interior {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun u => ∫ t in a..u, f t) (f x) x :=
  (ftc_closed_interval hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- SciCompR 5.4 and 11.1. Superposition for the first-order response. -/
theorem forced_superposition {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x y a k t p q : ℝ) :
    forced a k (p*x+q*y) (fun u => p*f u+q*g u) t =
      p*forced a k x f t + q*forced a k y g t := by
  have h (u : ℝ) : exp (k*(t-u))*(p*f u+q*g u) =
      p*(exp (k*(t-u))*f u)+q*(exp (k*(t-u))*g u) := by ring
  simp only [forced, h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/- SciCompR 10.8. Work in a fixed real diagonalization. -/
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem spectral_rank (V : Matrix n n ℝ) (hv : V.det ≠ 0) (d : n → ℝ) :
    (V * diagonal d * V⁻¹).rank = Fintype.card {i // d i ≠ 0} ∧
    ((V * diagonal d * V⁻¹).det = 0 ↔ ∃ i, d i = 0) := by
  have h := isUnit_iff_ne_zero.mpr hv
  rw [rank_mul_eq_left_of_isUnit_det _ _ (V.isUnit_nonsing_inv_det h),
    rank_mul_eq_right_of_isUnit_det _ _ h, rank_diagonal, (spectral_invariants V hv d).1]
  simp [Finset.prod_eq_zero_iff]

theorem spectral_inverse (V : Matrix n n ℝ) (hv : V.det ≠ 0)
    (d : n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (V * diagonal d * V⁻¹)⁻¹ = V * diagonal (fun i => (d i)⁻¹) * V⁻¹ := by
  have h := isUnit_iff_ne_zero.mpr hv
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V⁻¹ V, nonsing_inv_mul V h, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
  simp [hd, mul_nonsing_inv V h]

def spectralPower (V : Matrix n n ℝ) (d : n → ℝ) (t : ℝ) :=
  V * diagonal (fun i => d i ^ t) * V⁻¹

theorem real_spectral_powers (V : Matrix n n ℝ) (hv : V.det ≠ 0)
    (d : n → ℝ) (hd : ∀ i, 0 < d i) (s t : ℝ) (k : ℕ) :
    spectralPower V d k = (V * diagonal d * V⁻¹)^k ∧
    spectralPower V d (s+t) = spectralPower V d s * spectralPower V d t := by
  constructor
  · rw [spectral_powers V hv]; simp [spectralPower]
  · simp only [spectralPower, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹ V, nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hv), Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    simp_rw [Real.rpow_add (hd _)]

theorem symmetric_diagonalization {A : Matrix n n ℝ} (h : Aᵀ = A) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ*U = 1 ∧ U*Uᵀ = 1 ∧ A = U * diagonal d * Uᵀ := by
  have ha : A.IsHermitian := by simpa [IsHermitian] using h
  have se (B : Matrix n n ℝ) : star B = Bᵀ := by ext; simp
  refine ⟨ha.eigenvectorUnitary,ha.eigenvalues,?_,?_,?_⟩
  · simpa only [se] using ha.eigenvectorUnitary.property.1
  · simpa only [se] using ha.eigenvectorUnitary.property.2
  · simpa [se,Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id] using ha.spectral_theorem

end Series
end
end
