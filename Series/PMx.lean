module

public import Series.PK
public import Series.Foundations

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory Matrix

/- PMx 8.1–8.8. Directional derivatives in one random-effect coordinate. -/
theorem individual_positive {θ : ℝ} (h : 0 < θ) (η : ℝ) : 0 < θ*exp η := by positivity

theorem proportional_error (F ε₁ ε₂ : ℝ) :
    F + F*ε₁ + ε₂ - F = F*ε₁ + ε₂ := by ring

theorem concentration_sensitivity {A V : ℝ → ℝ} {a v η : ℝ}
    (ha : HasDerivAt A a η) (hv : HasDerivAt V v η) (h : V η ≠ 0) :
    HasDerivAt (fun u => A u / V u) ((a - v*(A η / V η)) / V η) η := by
  convert ha.div hv h using 1
  field_simp

theorem rate_sensitivities {ka k A B : ℝ → ℝ} {η da dk u v : ℝ}
    (ha : HasDerivAt ka da η) (hk : HasDerivAt k dk η)
    (hu : HasDerivAt A u η) (hv : HasDerivAt B v η) :
    HasDerivAt (fun x => -ka x * A x) (da * (-A η) + (-ka η)*u) η ∧
    HasDerivAt (fun x => ka x*A x - k x*B x)
      (da*A η + ka η*u - dk*B η - k η*v) η := by
  constructor
  · convert ha.neg.mul hu using 1; simp
  · convert (ha.mul hu).sub (hk.mul hv) using 1; ring

/- PMx 16.1–16.2 and 17.1–17.2. -/
theorem variability_factors (θ η κ : ℝ) :
    θ * exp (η+κ) = θ * exp η * exp κ := by rw [exp_add]; ring

theorem mixture_bounds {a b p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    a ≤ p*a+(1-p)*b ∧ p*a+(1-p)*b ≤ b := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hab)]

theorem nrs_range (L : ℝ) : 0 < 10/(1+exp (-L)) ∧ 10/(1+exp (-L)) < 10 := by
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith [exp_pos (-L)])⟩

theorem logistic_order {a b : ℝ} (h : b < a) (effect : ℝ) :
    1/(1+exp (-(b-effect))) < 1/(1+exp (-(a-effect))) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_right (exp_lt_exp.mpr (by linarith)) _

/-- PMx 18.1 with time-varying concentration. -/
def input (I K : ℝ) (C : ℝ → ℝ) (t : ℝ) := I * (1 - C t / (K + C t))

theorem turnover {K k : ℝ} (I : ℝ) (hK : 0 < K)
    {C : ℝ → ℝ} (hc : Continuous C) (hp : ∀ t, 0 ≤ C t) (t : ℝ) :
    let R := forced 0 (-k) (I/k) (input I K C)
    R 0 = I/k ∧ HasDerivAt R (I*(1-C t/(K+C t)) - k*R t) t := by
  have h : Continuous (input I K C) := by
    unfold input
    exact continuous_const.mul (continuous_const.sub
      (hc.div (continuous_const.add hc) fun u => (add_pos_of_pos_of_nonneg hK (hp u)).ne'))
  have e := forced_solution 0 (-k) (I/k) h t
  refine ⟨e.1, ?_⟩
  convert e.2 using 1; unfold input; ring

theorem turnover_baseline {K k : ℝ} (I : ℝ) (hk : 0 < k) (t : ℝ) :
    forced 0 (-k) (I/k) (input I K (fun _ => 0)) t = I/k := by
  have h : input I K (fun _ => 0) = fun _ => I := by ext; simp [input]
  rw [h]
  symm
  apply forced_unique (y := fun _ => I/k) (-k) 0 t continuous_const
  intro u _
  rw [show -k*(I/k)+I = 0 by field_simp; ring]
  exact hasDerivAt_const _ _

/- PMx 20.1–20.3. -/
def survival (h : ℝ → ℝ) (t : ℝ) := exp (-(∫ u in (0:ℝ)..t, h u))

theorem survival_model {h : ℝ → ℝ} (hc : Continuous h) (hp : ∀ u, 0 ≤ h u)
    {t : ℝ} (ht : 0 ≤ t) :
    survival h 0 = 1 ∧ 0 < survival h t ∧ survival h t ≤ 1 ∧
      HasDerivAt (survival h) (-h t * survival h t) t := by
  refine ⟨by simp [survival], exp_pos _, ?_, ?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg ht (fun x _ => hp x)))
  · unfold survival
    convert (ftc_derivative hc 0 t).neg.exp using 1; simp [mul_comm]

theorem censoring_likelihood (h : ℝ → ℝ) (t : ℝ) :
    h t ^ 0 * survival h t = survival h t ∧ h t ^ 1 * survival h t = h t * survival h t := by
  simp

theorem poisson_logpmf {r : ℝ} (hr : 0 < r) (y : ℕ) :
    log (r^y * exp (-r) / (y.factorial:ℝ)) = y*log r - r - log (Gamma (y+1)) := by
  rw [Gamma_nat_eq_factorial, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow]
  ring

/- CTDA 1.1, PKwR 16.4–16.5, 16.11–16.12, 16.15–16.16 and PMx 21.1. -/
def hill (E K H C : ℝ) := E * C^H / (K^H + C^H)

theorem hill_half {K : ℝ} (h : 0 < K) (E H B : ℝ) :
    hill E K H K = E/2 ∧ B + hill E K H K = B + E/2 :=
  ⟨emax_half E _ (rpow_pos_of_pos h H), baseline_half B E _ (rpow_pos_of_pos h H)⟩

theorem maturation_half {K : ℝ} (h : 0 < K) (CL H : ℝ) :
    CL * ((70:ℝ)/70)^(0.75:ℝ) * (K^H / (K^H + K^H)) = CL/2 := by
  have e := (hill_half h 1 H 0).1
  simp only [hill, one_mul] at e
  rw [e]; norm_num; ring

theorem hill_midpoint_slope {K : ℝ} (hk : 0 < K) (E H : ℝ) :
    HasDerivAt (hill E K H) (E*H/(4*K)) K := by
  have h := Real.hasDerivAt_rpow_const (p := H) (Or.inl hk.ne')
  have hp := rpow_pos_of_pos hk H
  have d := (h.const_mul E).div (h.const_add (K^H)) (by dsimp; positivity)
  unfold hill
  convert d using 1
  rw [rpow_sub_one hk.ne']
  field_simp; ring

theorem hill_logit {E K C : ℝ} (he : 0 < E) (hk : 0 < K) (hc : 0 < C) (H : ℝ) :
    log (hill E K H C / (E - hill E K H C)) = H * (log C - log K) := by
  have hp := rpow_pos_of_pos hk H
  have hq := rpow_pos_of_pos hc H
  have h : E - hill E K H C = E*K^H / (K^H+C^H) := by unfold hill; field_simp; ring
  rw [h, show hill E K H C / (E*K^H / (K^H+C^H)) = C^H / K^H by unfold hill; field_simp,
      log_div hq.ne' hp.ne', log_rpow hc, log_rpow hk]
  ring

theorem operational_emax {τ : ℝ} (ht : 0 ≤ τ) (E C K : ℝ) :
    E*τ*C / (K+(1+τ)*C) = (E*τ/(1+τ))*C / (K/(1+τ)+C) := by
  have h : 0 < 1+τ := by positivity
  rw [show K/(1+τ)+C = (K+(1+τ)*C)/(1+τ) by field_simp,
    div_mul_eq_mul_div, div_div_div_cancel_right₀ h.ne']

theorem effect_duration {k : ℝ} (hk : 0 < k) (r : ℝ) :
    log r / k = log 2 / k * logb 2 r := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold logb; field_simp

theorem half_effect_time {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (E : ℝ) :
    let t := log 2 / k * logb 2 (2+r)
    E*(r*decay k t)/(1+r*decay k t) = (E*r/(1+r))/2 := by
  intro t
  have h : decay k t = 1/(2+r) := by
    unfold decay t
    rw [← effect_duration hk, neg_mul, mul_div_cancel₀ _ hk.ne', exp_neg,
      exp_log (by positivity), one_div]
  rw [h]; field_simp; ring

/-- PMx 22.2. FO information is symmetric when the inverse covariance W is symmetric. -/
theorem fim_symmetric {n : Type*} [Fintype n] {W : Matrix n n ℝ} (hw : Wᵀ = W)
    (A B : Matrix n n ℝ) (u v : n → ℝ) :
    u ⬝ᵥ (W *ᵥ v) + 1/2 * (W*A*W*B).trace =
    v ⬝ᵥ (W *ᵥ u) + 1/2 * (W*B*W*A).trace := by
  have e : u ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (W *ᵥ u) := by
    rw [dotProduct_mulVec, ← hw, vecMul_transpose, hw, dotProduct_comm]
  rw [e, Matrix.mul_assoc (W*A) W B, Matrix.trace_mul_comm (W*A) (W*B),
    Matrix.mul_assoc (W*B) W A]

end Series
end
end
