module

public import Series.Pivots
public import Series.PK
public import Series.Foundations

@[expose] public section
noncomputable section
namespace Series

open MeasureTheory ProbabilityTheory Real Matrix

/-- SciCompR 4.1 and PKwR 9.1. Exact on a linear interpolant. -/
theorem linear_trapezoid (a b m c : ℝ) :
    (∫ t in a..b, (m*t+c)) = ((m*a+c)+(m*b+c))/2*(b-a) := by
  have hd (x : ℝ) : HasDerivAt (fun t => m/2*t^2+c*t) (m*x+c) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul (m/2)).add
      ((hasDerivAt_id' x).const_mul c) using 1
    simp; ring
  rw [ftc_eval (f := fun t => m*t+c) (by fun_prop) (fun x _ => hd x)]
  ring

/-- CTDA 7 and PKwR 9.13. Different sample sizes at different times.
    Each group can use any uncorrelated observations with common first two moments. -/
theorem bailer_from_samples {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ι → ℕ} (hm : ∀ i, 2 ≤ m i)
    (w μ v : ι → ℝ) (Y : ∀ i, Fin (m i) → Ω → ℝ)
    (h : ∀ i j, MemLp (Y i j) 2 P)
    (he : ∀ i j, ∫ ω, Y i j ω ∂P = μ i) (hv : ∀ i j, variance (Y i j) P = v i)
    (hw : ∀ i j k, j ≠ k → covariance (Y i j) (Y i k) P = 0)
    (hc : ∀ i j, i ≠ j → covariance (avg (Y i)) (avg (Y j)) P = 0) :
    (∫ ω, ∑ i, (w i)^2 * ((rss (Y i) ω / ((m i:ℝ)-1)) / m i) ∂P) =
      variance (fun ω => ∑ i, w i * avg (Y i) ω) P := by
  apply bailer_unbiased (Z := fun i => avg (Y i)) w m
    (fun i ω => rss (Y i) ω / ((m i:ℝ)-1)) v (fun i => avg_memLp (h i)) hc
  · intro i
    exact (avg_moments (by have := hm i; omega) (h i) (he i) (hv i) (hw i)).2
  · exact fun i => (rss_integrable (h i)).div_const _
  · exact fun i => (sample_variance_unbiased (hm i) (h i) (he i) (hv i) (hw i)).1

/-- SciCompR 7.3. Compare the MGF of the sum with that of χ² with summed degrees of freedom. -/
theorem chi_square_sum_mgf {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (ν : ι → ℝ) (hv : ∀ i, 0 < ν i)
    (hx : ∀ i, HasLaw (X i) (chi (ν i)) P) (hi : iIndepFun X P) {t : ℝ} (ht : t < 1/2) :
    mgf (∑ i, X i) P t = mgf id (chi (∑ i, ν i)) t := by
  have hp : 0 < 1-2*t := by linarith
  have hsum := Finset.sum_pos (s := Finset.univ) (fun i _ => hv i) Finset.univ_nonempty
  have e (v : ℝ) (h : 0 < v) : mgf id (chi v) t = exp (log (1-2*t)*(-(v/2))) := by
    rw [chi, gamma_scale_mgf (by positivity) (by norm_num) ht, rpow_def_of_pos hp]
  have h (i : ι) : mgf (X i) P t = exp (log (1-2*t)*(-(ν i/2))) := by
    rw [← mgf_id_map (hx i).aemeasurable, (hx i).map_eq, e _ (hv i)]
  rw [hi.mgf_sum₀ (fun i => (hx i).aemeasurable), e _ hsum]
  simp_rw [h]
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div]

/-- CTDA 15.1–15.3, componentwise form of Cov(Zu+ε) = ZGZᵀ + R. -/
theorem mixed_covariance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (u : ι → Ω → ℝ)
    (hu : ∀ i, MemLp (u i) 2 P) (a b : ι → ℝ) {e f : Ω → ℝ}
    (he : MemLp e 2 P) (hf : MemLp f 2 P) (huf : ∀ i, covariance (u i) f P = 0)
    (heu : ∀ j, covariance e (u j) P = 0) :
    covariance ((∑ i, fun ω => a i*u i ω) + e) ((∑ i, fun ω => b i*u i ω) + f) P =
      (∑ i, ∑ j, a i * b j * covariance (u i) (u j) P) + covariance e f P := by
  let U := fun i ω => a i*u i ω
  let V := fun i ω => b i*u i ω
  have ha (i) : MemLp (U i) 2 P := (hu i).const_mul _
  have hb (i) : MemLp (V i) 2 P := (hu i).const_mul _
  have hs : MemLp (∑ i, U i) 2 P := by
    rw [show (∑ i, U i) = fun ω => ∑ i, U i ω by ext; simp]
    exact memLp_finsetSum _ fun i _ => ha i
  have ht : MemLp (∑ i, V i) 2 P := by
    rw [show (∑ i, V i) = fun ω => ∑ i, V i ω by ext; simp]
    exact memLp_finsetSum _ fun i _ => hb i
  rw [covariance_add_left hs he (ht.add hf), covariance_add_right hs ht hf,
    covariance_add_right he ht hf, covariance_sum_sum ha hb,
    covariance_sum_left ha hf, covariance_sum_right hb he]
  simp only [U, V, covariance_const_mul_left, covariance_const_mul_right, huf, heu,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- PKwR 7.9–7.12. Recover all three microscopic rates. -/
theorem recover_rates {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {D V : ℝ} (hd : 0 < D) (hv : 0 < V) :
    let α := fast a b c
    let β := slow a b c
    let A := D*(α-c)/(V*(α-β))
    let B := D*(c-β)/(V*(α-β))
    (A*β+B*α)/(A+B) = c ∧ α*β/c = a ∧ α+β-a-c = b ∧ D/(A+B) = V := by
  intro α β A B
  have e := two_comp_interlace ha hb hc
  have hab : β < α := lt_trans e.1 e.2.1
  obtain ⟨_,h₁,h₂⟩ := biexponential_inverse (c := c) hd hv hab
  obtain ⟨_,_,hs,hp,_⟩ := two_comp_roots ha hb.le hc
  exact ⟨h₁, by unfold α β; rw [mul_comm, hp, mul_div_cancel_right₀ _ hc.ne'],
    by unfold α β; linarith, h₂⟩

end Series
end
end
