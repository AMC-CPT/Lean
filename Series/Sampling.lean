module

public import Series.Foundations

@[expose] public section
noncomputable section
namespace Series

open ProbabilityTheory MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ}

/-- PKwR 9.13 with all cross terms retained. -/
theorem weighted_covariance (w : ι → ℝ) (h : ∀ i, MemLp (Z i) 2 P) :
    variance (fun ω => ∑ i, w i * Z i ω) P =
      ∑ i, ∑ j, w i * w j * covariance (Z i) (Z j) P := by
  have e : (fun ω => ∑ i, w i * Z i ω) = ∑ i, fun ω => w i * Z i ω := by
    ext; simp
  rw [e, variance_sum (fun i => (h i).const_mul (w i))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

theorem uncorrelated_variance (h : ∀ i, MemLp (Z i) 2 P)
    (hc : ∀ i j, i ≠ j → covariance (Z i) (Z j) P = 0) :
    variance (fun ω => ∑ i, Z i ω) P = ∑ i, variance (Z i) P := by
  have e : (fun ω => ∑ i, Z i ω) = ∑ i, Z i := by ext; simp
  rw [e, variance_sum h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => hc i j hji.symm) (by simp),
    covariance_self (h i).aemeasurable]

theorem weighted_uncorrelated (w : ι → ℝ) (h : ∀ i, MemLp (Z i) 2 P)
    (hc : ∀ i j, i ≠ j → covariance (Z i) (Z j) P = 0) :
    variance (fun ω => ∑ i, w i * Z i ω) P = ∑ i, (w i)^2 * variance (Z i) P := by
  rw [weighted_covariance w h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hc i j hji.symm, mul_zero]) (by simp),
    covariance_self (h i).aemeasurable, sq]

variable {n : ℕ} {X : Fin n → Ω → ℝ} {μ v : ℝ}

def avg (X : Fin n → Ω → ℝ) (ω : Ω) := (∑ i, X i ω) / n
def rss (X : Fin n → Ω → ℝ) (ω : Ω) := ∑ i, (X i ω - avg X ω)^2

omit [IsProbabilityMeasure P] in
theorem avg_memLp (h : ∀ i, MemLp (X i) 2 P) : MemLp (avg X) 2 P := by
  change MemLp (fun ω => (∑ i, X i ω) / (n:ℝ)) 2 P
  simpa only [div_eq_inv_mul] using
    (memLp_finsetSum Finset.univ (fun i _ => h i)).const_mul (n:ℝ)⁻¹

/-- SciCompR 7.5. Common moments and uncorrelated pairs suffice. -/
theorem avg_moments (hn : 0 < n) (h : ∀ i, MemLp (X i) 2 P)
    (he : ∀ i, ∫ ω, X i ω ∂P = μ) (hv : ∀ i, variance (X i) P = v)
    (hc : ∀ i j, i ≠ j → covariance (X i) (X j) P = 0) :
    (∫ ω, avg X ω ∂P) = μ ∧ variance (avg X) P = v / n := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  constructor
  · unfold avg
    rw [integral_div, integral_finsetSum _ (fun i _ => (h i).integrable (by norm_num))]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have e : avg X = fun ω => (n:ℝ)⁻¹ * ∑ i, X i ω := by ext; simp [avg, div_eq_inv_mul]
    rw [e, variance_const_mul, uncorrelated_variance h hc]
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem iid_avg (hn : 0 < n) {Y : Ω → ℝ} (hy : MemLp Y 2 P)
    (hd : ∀ i, IdentDistrib (X i) Y P P) (hi : iIndepFun X P) :
    (∫ ω, avg X ω ∂P) = (∫ ω, Y ω ∂P) ∧ variance (avg X) P = variance Y P / n := by
  have h i := (hd i).memLp_iff.mpr hy
  exact avg_moments hn h (fun i => (hd i).integral_eq) (fun i => (hd i).variance_eq)
    (fun i j hij => (hi.indepFun hij).covariance_eq_zero (h i) (h j))

omit [IsProbabilityMeasure P] in
/-- SciCompR 7.1, including the degenerate Gaussian. -/
theorem gaussian_moments {Y : Ω → ℝ} {s : NNReal} (h : HasLaw Y (gaussianReal μ s) P) :
    (∫ ω, Y ω ∂P) = μ ∧ variance Y P = s := by
  rw [h.integral_eq, h.variance_eq, integral_id_gaussianReal, variance_id_gaussianReal]
  exact ⟨rfl, rfl⟩

theorem gaussian_avg (hn : 0 < n) {s : NNReal}
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ s) P) (hi : iIndepFun X P) :
    HasLaw (avg X) (gaussianReal μ ((s:ℝ)/n).toNNReal) P := by
  have h i : MemLp (X i) 2 P := (hx i).hasGaussianLaw.memLp (by norm_num)
  have hm := avg_moments hn h (fun i => (gaussian_moments (hx i)).1)
    (fun i => (gaussian_moments (hx i)).2)
    (fun i j hij => (hi.indepFun hij).covariance_eq_zero (h i) (h j))
  have hg : HasGaussianLaw (avg X) P := by
    have e : avg X = (n:ℝ)⁻¹ • ∑ i, X i := by ext; simp [avg, div_eq_inv_mul]
    rw [e]
    exact (hi.hasGaussianLaw_sum (fun i => (hx i).hasGaussianLaw)).smul _
  exact ⟨(avg_memLp h).aemeasurable, by rw [hg.map_eq_gaussianReal, hm.1, hm.2]⟩

omit [IsProbabilityMeasure P] in
theorem rss_integrable (h : ∀ i, MemLp (X i) 2 P) : Integrable (rss X) P :=
  integrable_finsetSum _ (f := fun i ω => (X i ω - avg X ω)^2)
    (fun i _ => ((h i).sub (avg_memLp h)).integrable_sq)

/-- CTDA ch. 7. E[RSS] derived from the pointwise centering identity. -/
theorem rss_expect (hn : 0 < n) (h : ∀ i, MemLp (X i) 2 P)
    (he : ∀ i, ∫ ω, X i ω ∂P = μ) (hv : ∀ i, variance (X i) P = v)
    (hc : ∀ i j, i ≠ j → covariance (X i) (X j) P = 0) :
    ∫ ω, rss X ω ∂P = ((n:ℝ)-1)*v := by
  obtain ⟨hm,hs⟩ := avg_moments hn h he hv hc
  have eq : (fun ω => ∑ i, (X i ω - μ)^2) =
      fun ω => rss X ω + (n:ℝ)*(avg X ω - μ)^2 :=
    funext fun ω => centered_ss_shift hn (fun i => X i ω) μ
  have ha : ∫ ω, (avg X ω - μ)^2 ∂P = v / n := by
    rwa [variance_eq_integral (avg_memLp h).aemeasurable, hm] at hs
  have hi (i : Fin n) : ∫ ω, (X i ω - μ)^2 ∂P = v := by
    simpa only [variance_eq_integral (h i).aemeasurable, he] using hv i
  have hin (i : Fin n) : Integrable (fun ω => (X i ω - μ)^2) P :=
    ((h i).sub (memLp_const μ)).integrable_sq
  have hin' : Integrable (fun ω => (avg X ω - μ)^2) P :=
    ((avg_memLp h).sub (memLp_const μ)).integrable_sq
  have e := congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) eq
  rw [integral_finsetSum _ (fun i _ => hin i), integral_add (rss_integrable h)
    (hin'.const_mul _), integral_const_mul, ha, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at e
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  linarith

theorem sample_variance_unbiased (hn : 2 ≤ n) (h : ∀ i, MemLp (X i) 2 P)
    (he : ∀ i, ∫ ω, X i ω ∂P = μ) (hv : ∀ i, variance (X i) P = v)
    (hc : ∀ i j, i ≠ j → covariance (X i) (X j) P = 0) :
    (∫ ω, rss X ω / ((n:ℝ)-1) ∂P) = v ∧
    (∫ ω, rss X ω / (n:ℝ) ∂P) = ((n:ℝ)-1)/n*v := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rw [integral_div, integral_div, rss_expect (by omega) h he hv hc]
  exact ⟨mul_div_cancel_left₀ _ (by linarith), by ring⟩

theorem mle_strict_bias (hn : 0 < n) (hv : 0 < v) : ((n:ℝ)-1)/n*v < v := by
  exact mul_lt_of_lt_one_left hv ((div_lt_one (by positivity)).mpr (by linarith))

/-- PKwR 9.12. n+1 adjacent intervals, including the two-endpoint case. -/
theorem trapezoid_weights (t y : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (y i + y (i+1))/2 * (t (i+1) - t i) =
      (t 1 - t 0)/2*y 0 +
      (∑ i ∈ Finset.range n, (t (i+2) - t i)/2*y (i+1)) +
      (t (n+1) - t n)/2*y (n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun i => (t (i+2) - t i)/2*y (i+1))]
    ring

/-- PKwR 9.13. The estimates need not be independent of the corresponding means. -/
theorem bailer_unbiased (w : ι → ℝ) (m : ι → ℕ) (s₂ : ι → Ω → ℝ) (σ₂ : ι → ℝ)
    (h : ∀ i, MemLp (Z i) 2 P)
    (hc : ∀ i j, i ≠ j → covariance (Z i) (Z j) P = 0)
    (hv : ∀ i, variance (Z i) P = σ₂ i / m i)
    (hs : ∀ i, Integrable (s₂ i) P) (he : ∀ i, ∫ ω, s₂ i ω ∂P = σ₂ i) :
    (∫ ω, ∑ i, (w i)^2 * (s₂ i ω / m i) ∂P) =
      variance (fun ω => ∑ i, w i * Z i ω) P := by
  rw [weighted_uncorrelated w h hc,
    integral_finsetSum _ (f := fun i ω => (w i)^2 * (s₂ i ω / m i))
      (fun i _ => ((hs i).div_const _).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_div, he, hv]

end Series
end
end
