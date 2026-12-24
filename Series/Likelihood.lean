module

public import Series.Foundations

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory
variable {ι : Type*} [Fintype ι]

/- CTDA 9.1–9.3, 9.6–9.8, 9.11. -/
theorem log_likelihood {f : ι → ℝ} (h : ∀ i, 0 < f i) :
    log (∏ i, f i) = ∑ i, log (f i) := log_prod (fun i _ => (h i).ne')

theorem likelihood_region {L M k : ℝ} (hL : 0 < L) (hM : 0 < M) (hk : 0 < k) :
    (1/k ≤ L/M ↔ M/k ≤ L) ∧ (M/k ≤ L ↔ log M - log L ≤ log k) := by
  constructor
  · rw [div_le_div_iff₀ hk hM, div_le_iff₀ hk, one_mul]
  · rw [← log_le_log_iff (div_pos hM hk) hL, log_div hM.ne' hk.ne']
    constructor <;> intro h <;> linarith

theorem score_zero {L : ℝ → ℝ} {θ : ℝ} (h : IsLocalMax L θ) (hp : 0 < L θ)
    (hd : DifferentiableAt ℝ L θ) : deriv (fun x => log (L x)) θ = 0 := by
  rw [((hd.hasDerivAt).log hp.ne').deriv, h.deriv_eq_zero, zero_div]

theorem wilks_identity {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (hle : L ≤ M) :
    -2 * log (L/M) = 2 * (log M - log L) ∧ 0 ≤ -2 * log (L/M) := by
  rw [log_div hL.ne' hM.ne']
  exact ⟨by ring, by linarith [Real.log_le_log hL hle]⟩

/-- Negative twice log likelihood of an iid normal sample with residual sum Q. -/
def normalCost (n Q v : ℝ) := n*log (2*π*v) + Q/v

theorem normal_profile {n Q : ℝ} (hn : 0 < n) (hq : 0 < Q) :
    -normalCost n Q (Q/n)/2 = -n/2 * (log (2*π*(Q/n))+1) := by
  unfold normalCost; field_simp

theorem normal_cost_min {n Q v : ℝ} (hn : 0 < n) (hq : 0 < Q) (hv : 0 < v) :
    normalCost n Q (Q/n) ≤ normalCost n Q v ∧
    (normalCost n Q (Q/n) = normalCost n Q v ↔ v = Q/n) := by
  have he : normalCost n Q v - normalCost n Q (Q/n) =
      n * ((Q/n)/v - 1 - log ((Q/n)/v)) := by
    unfold normalCost
    rw [log_mul (by positivity) hv.ne', log_mul (by positivity) (div_pos hq hn).ne',
      log_div (div_pos hq hn).ne' hv.ne']
    field_simp; ring
  have hp := div_pos (div_pos hq hn) hv
  constructor
  · apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg hn.le (sub_nonneg.mpr (log_le_sub_one_of_pos hp))
  · constructor
    · intro h
      by_contra hne
      have e : (Q/n)/v ≠ 1 := fun e => hne ((div_eq_one_iff_eq hv.ne').mp e).symm
      have hlt := mul_pos hn (sub_pos.mpr (log_lt_sub_one_of_pos hp e))
      linarith
    · intro h; rw [h]

/-- The joint optimizer is unique when the data are not constant. -/
theorem normal_joint_mle {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a v : ℝ) (hv : 0 < v)
    (hq : 0 < ∑ i, (x i - (∑ j, x j)/n)^2) :
    let m := (∑ i, x i)/n
    let Q := ∑ i, (x i - m)^2
    normalCost n Q (Q/n) ≤ normalCost n (∑ i, (x i-a)^2) v ∧
    (normalCost n Q (Q/n) = normalCost n (∑ i, (x i-a)^2) v ↔ a = m ∧ v = Q/n) := by
  intro m Q
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨hl, he⟩ := normal_cost_min hp hq hv
  have e : normalCost n (∑ i, (x i-a)^2) v = normalCost n Q v + n*(m-a)^2/v := by
    rw [centered_ss_shift hn]; unfold normalCost; dsimp only [Q, m]; ring
  rw [e]
  have hvv : 0 ≤ (n:ℝ)*(m-a)^2/v := by positivity
  change normalCost n Q (Q/n) ≤ normalCost n Q v at hl
  refine ⟨by linarith, ?_⟩
  constructor
  · intro eq
    refine ⟨?_, he.mp (by change normalCost n Q (Q/n) = normalCost n Q v; linarith)⟩
    by_contra han
    have hs : 0 < (n:ℝ)*(m-a)^2/v :=
      div_pos (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm han)))) hv
    linarith
  · rintro ⟨rfl, rfl⟩; simp

/- CTDA 11–12. Orthogonality is stated, not silently assumed for fitted values. -/
theorem sst_split (y f : ι → ℝ) (m : ℝ) (ho : ∑ i, (y i-f i)*(f i-m) = 0) :
    ∑ i, (y i-m)^2 = ∑ i, (y i-f i)^2 + ∑ i, (f i-m)^2 := by
  have e i : (y i-m)^2 = (y i-f i)^2 + (f i-m)^2 + 2*((y i-f i)*(f i-m)) := by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ho]; ring

theorem regression_sst (y f : ι → ℝ) (m : ℝ)
    (h₀ : ∑ i, (y i-f i) = 0) (h₁ : ∑ i, (y i-f i)*f i = 0) :
    ∑ i, (y i-m)^2 = ∑ i, (y i-f i)^2 + ∑ i, (f i-m)^2 := by
  apply sst_split
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h₀, h₁]; ring

theorem least_squares {κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (b u : κ → ℝ)
    (h : X.transpose.mulVec (y-X.mulVec b) = 0) :
    (y-X.mulVec b) ⬝ᵥ (y-X.mulVec b) ≤ (y-X.mulVec u) ⬝ᵥ (y-X.mulVec u) := by
  let r := y-X.mulVec b
  let d := X.mulVec (b-u)
  have e : y-X.mulVec u = r+d := by unfold r d; rw [Matrix.mulVec_sub]; abel
  have ho : d ⬝ᵥ r = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, zero_dotProduct]
  have hp : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  change r ⬝ᵥ r ≤ _
  rw [e, add_dotProduct, dotProduct_add, dotProduct_add, ho, dotProduct_comm r d, ho]
  linarith

/-- CTDA 16.3–16.5. det is the covariance determinant and q the quadratic form. -/
theorem multivariate_loglik {d : ℝ} (hd : 0 < d) (n q : ℝ) :
    -2 * log ((2*π)^(-n/2) * d^(-(1:ℝ)/2) * exp (-q/2)) =
      n*log (2*π) + log d + q := by
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow hd, log_exp]
  ring

/-- CTDA 17.2 and PMx 8.3 under zero covariance of the two errors. -/
theorem combined_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e f : Ω → ℝ} (he : MemLp e 2 P) (hf : MemLp f 2 P)
    (h₁ : ∫ x, e x ∂P = 0) (h₂ : ∫ x, f x ∂P = 0)
    (hc : covariance e f P = 0) (F : ℝ) :
    (∫ x, F + F*e x + f x ∂P) = F ∧
    variance (fun x => F + F*e x + f x) P = F^2*variance e P + variance f P := by
  have hi := expect_affine_pair (he.integrable (by norm_num)) (hf.integrable (by norm_num)) F 1 F
  have hv := variance_affine_pair he hf F 1 F
  have eq (x : Ω) : F*e x + 1*f x + F = F + F*e x + f x := by ring
  simp_rw [eq] at hi hv
  rw [hi,hv,h₁,h₂,hc]; simp

theorem ratio_interval {x y l u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : 0 < l) (hu : 0 < u) :
    (l ≤ x/y ∧ x/y ≤ u) ↔ (log l ≤ log x-log y ∧ log x-log y ≤ log u) := by
  rw [← log_div hx.ne' hy.ne', log_le_log_iff hl (div_pos hx hy), log_le_log_iff (div_pos hx hy) hu]

theorem drift_sample_size {n δ θ : ℝ} (hn : 0 ≤ n) (hd : δ ≠ 0)
    (h : θ = δ*√n) : n = (θ/δ)^2 := by rw [h, mul_div_cancel_left₀ _ hd, sq_sqrt hn]

/-- CTDA 23.6–23.7. Solve the equality of the two Bernoulli log likelihoods. -/
theorem bernoulli_boundary {a b : ℝ} (ha : 0 < a) (hb : b < 1) (h : a < b) (x : ℝ) :
    (x*log a+(1-x)*log (1-a) = x*log b+(1-x)*log (1-b)) ↔
    x = log ((1-a)/(1-b))/log (b*(1-a)/(a*(1-b))) := by
  have hp : 0 < 1-b := by linarith
  have hq : 0 < 1-a := by linarith
  have hb' := ha.trans h
  have hd : 0 < log (b*(1-a)/(a*(1-b))) := log_pos
    ((one_lt_div (by positivity)).mpr (by nlinarith))
  rw [eq_div_iff hd.ne', log_div hq.ne' hp.ne', log_div (by positivity) (by positivity),
    log_mul hb'.ne' hq.ne', log_mul ha.ne' hp.ne']
  constructor <;> intro e <;> linarith

end Series
end
end
