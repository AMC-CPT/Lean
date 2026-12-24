module

public import Series.Likelihood

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory

/- CTDA 2.3 and 2.4. Three correlations satisfy the Gram determinant bound. -/
theorem correlation_range (x y z : ℝ) :
    0 ≤ 1 + 2*x*y*z - x^2 - y^2 - z^2 ↔
    0 ≤ (1-x^2)*(1-y^2) ∧
    x*y - √((1-x^2)*(1-y^2)) ≤ z ∧ z ≤ x*y + √((1-x^2)*(1-y^2)) := by
  have h : 0 ≤ 1 + 2*x*y*z - x^2 - y^2 - z^2 ↔
      (z-x*y)^2 ≤ (1-x^2)*(1-y^2) := by constructor <;> intro h <;> linarith
  rw [h]
  constructor
  · intro e
    have hp := (sq_nonneg _).trans e
    have he := Real.sq_sqrt hp
    have hp' := Real.sqrt_nonneg ((1-x^2)*(1-y^2))
    exact ⟨hp,by nlinarith,by nlinarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    nlinarith [Real.sq_sqrt h₁, mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]

theorem standardized_rate {ι : Type*} [Fintype ι] (w m : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i)
    {a b : ℝ} (ha : ∀ i, a ≤ m i) (hb : ∀ i, m i ≤ b) :
    a ≤ (∑ i, m i * w i)/(∑ i, w i) ∧ (∑ i, m i * w i)/(∑ i, w i) ≤ b := by
  rw [le_div_iff₀ hp, div_le_iff₀ hp, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hw i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hw i)⟩

/- CTDA 9.1, 9.3–9.5 and 20.1. -/
theorem relative_likelihood {L M c : ℝ} (h : 0 < L) (hle : L ≤ M) (hc : 0 < c) :
    (c*L)/(c*M) = L/M ∧ 0 < L/M ∧ L/M ≤ 1 :=
  ⟨mul_div_mul_left _ _ hc.ne', div_pos h (h.trans_le hle),
    (div_le_one (h.trans_le hle)).mpr hle⟩

/-- Invariance of a maximum under profiling along any map, including many-to-one maps. -/
theorem mle_profile_map {α β : Type*} (L : α → ℝ) (g : α → β) (m : α)
    (hm : ∀ x, L x ≤ L m) :
    let P := fun b => sSup (L '' {x | g x = b})
    P (g m) = L m ∧ ∀ x, P (g x) ≤ P (g m) := by
  let P := fun b => sSup (L '' {x | g x = b})
  have ub (x : α) : L m ∈ upperBounds (L '' {y | g y = g x}) := by
    rintro _ ⟨a,_,rfl⟩; exact hm a
  have mem (x : α) : L x ∈ L '' {y | g y = g x} := ⟨x,rfl,rfl⟩
  have u (x : α) : P (g x) ≤ L m := csSup_le ⟨_,mem x⟩ (ub x)
  have e := le_antisymm (u m) (le_csSup ⟨_,ub m⟩ (mem m))
  exact ⟨e,fun x => (u x).trans e.ge⟩

theorem posterior_normalized {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (L p : α → ℝ) (hL : ∀ x, 0 ≤ L x) (hp : ∀ x, 0 ≤ p x)
    (h : 0 < ∫ x, L x*p x ∂μ) :
    let Z := ∫ x, L x*p x ∂μ
    (∀ x, 0 ≤ L x*p x / Z) ∧ (∫ x, L x*p x / Z ∂μ) = 1 := by
  dsimp only
  exact ⟨fun x => div_nonneg (mul_nonneg (hL x) (hp x)) h.le,
    by rw [integral_div, div_self h.ne']⟩

/- CTDA 9.9–9.14 and PMx 9.2. These are identities at finite sample size. -/
theorem normal_profile_deviance {n U Q : ℝ} (hn : 0 < n) (hu : 0 < U) (hq : 0 < Q) :
    normalCost n U (U/n) - normalCost n Q (Q/n) = n*log (U/Q) := by
  have e := normal_profile hn hu
  have f := normal_profile hn hq
  have l : log (2*π*(U/n)) - log (2*π*(Q/n)) = log (U/Q) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1; field_simp
  rw [← l]; linarith

theorem normal_mean_lr {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (a : ℝ)
    (hq : 0 < ∑ i, (x i - (∑ j, x j)/n)^2) :
    let m := (∑ i, x i)/n
    let Q := ∑ i, (x i-m)^2
    let U := ∑ i, (x i-a)^2
    let t := (m-a)/√(Q/((n:ℝ)-1)/n)
    normalCost n U (U/n) - normalCost n Q (Q/n) =
      n*log (1+t^2/((n:ℝ)-1)) := by
  intro m Q U t
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hn₁ := sub_pos.mpr hn'
  have h : U = Q+n*(m-a)^2 := centered_ss_shift (by omega) x a
  have hq' : 0 < Q := hq
  rw [normal_profile_deviance hn₀ (by rw [h]; positivity) hq', h]
  unfold t
  rw [div_pow, Real.sq_sqrt (by positivity)]
  congr 2
  field_simp

theorem known_variance_lr {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ)
    {v : ℝ} (hv : 0 < v) :
    let m := (∑ i, x i)/n
    normalCost n (∑ i, (x i-a)^2) v - normalCost n (∑ i, (x i-m)^2) v =
      ((m-a)/√(v/n))^2 := by
  intro m
  rw [centered_ss_shift hn x a, div_pow, Real.sq_sqrt (by positivity)]
  unfold normalCost m
  field_simp; ring

theorem nested_f_lr {n U Q p q : ℝ} (hn : 0 < n) (hu : 0 < U)
    (hq : 0 < Q) (hp : 0 < p) (hr : 0 < q) :
    let F := ((U-Q)/p)/(Q/q)
    let Δ := (normalCost n U (U/n) - normalCost n Q (Q/n))/2
    F = (exp (2*Δ/n)-1)*q/p ∧ exp (-Δ) = (1+p/q*F)^(-n/2) := by
  dsimp only
  rw [normal_profile_deviance hn hu hq, show 2*(n*log (U/Q)/2)/n = log (U/Q)
    by field_simp, exp_log (by positivity)]
  constructor
  · field_simp
  · rw [show 1+p/q*((U-Q)/p/(Q/q)) = U/Q by field_simp; ring,
      rpow_def_of_pos (by positivity)]
    congr 1; ring

theorem f_log_cutoff {n q F k : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hf : 0 ≤ F) (_hk : 0 < k) :
    log k = n/2*log (1+F/q) ↔ F = q*(exp (2*log k/n)-1) := by
  have h : 0 < 1+F/q := by positivity
  constructor
  · intro e
    rw [e, show 2*(n/2*log (1+F/q))/n = log (1+F/q) by field_simp,
      exp_log h]; field_simp; ring
  · intro e
    rw [e, show 1+q*(exp (2*log k/n)-1)/q = exp (2*log k/n) by field_simp; ring,
      log_exp]; field_simp

end Series
end
end
