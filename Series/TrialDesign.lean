module

public import Series.Likelihood
public import Series.Distributions

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory

/- CTDA 17.5. Bounded parameter transform and its calibration. -/
def boundedEstimate (L U α x : ℝ) := L + (U-L)*exp (x-α)/(1+exp (x-α))

theorem estimate_between {L U : ℝ} (h : L < U) (α x : ℝ) :
    L < boundedEstimate L U α x ∧ boundedEstimate L U α x < U := by
  unfold boundedEstimate
  have hp := sub_pos.mpr h
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith

theorem calibrate_estimate {L U B : ℝ} (hl : L < B) (hu : B < U) (x : ℝ) :
    let p := (B-L)/(U-L)
    boundedEstimate L U (x-log (p/(1-p))) x = B := by
  intro p
  have ha := sub_pos.mpr hl
  have hb := sub_pos.mpr hu
  have hc := sub_pos.mpr (hl.trans hu)
  have h : p/(1-p) = (B-L)/(U-B) := by
    have he : 1-p = (U-B)/(U-L) := by unfold p; field_simp; ring
    rw [he]; unfold p; field_simp
  rw [boundedEstimate, sub_sub_cancel, h, exp_log (by positivity)]
  field_simp; ring

/- CTDA 18.1–18.4 and 22.4. Solve the design equations for positive effect size. -/
theorem two_arm_size {n σ d z : ℝ} (hn : 0 < n) (hs : 0 < σ)
    (hd : 0 < d) (hz : 0 < z) :
    d / √(2*σ^2/n) = z ↔ n = 2*σ^2*z^2/d^2 := by
  rw [div_eq_iff (by positivity), ← pow_left_inj₀ hd.le (by positivity : 0 ≤ z*√(2*σ^2/n))
    (by decide : (2:ℕ) ≠ 0), mul_pow, sq_sqrt (by positivity)]
  field_simp

theorem two_proportion_size {n d : ℝ} (hn : 0 ≤ n) (hd : d ≠ 0)
    (p q a b : ℝ) (h : √n*d = a*√(2*((p+q)/2)*(1-(p+q)/2)) +
      b*√(p*(1-p)+q*(1-q))) :
    n = (a*√(2*((p+q)/2)*(1-(p+q)/2)) + b*√(p*(1-p)+q*(1-q)))^2 / d^2 := by
  rw [← h, mul_pow, sq_sqrt hn]; field_simp

theorem events_from_drift {d φ θ : ℝ} (hd : 0 ≤ d) (hp : φ ≠ 0)
    (h : θ = φ * √d / 2) : d = 4 * θ^2 / φ^2 := by
  rw [h, div_pow, mul_pow, sq_sqrt hd]; field_simp; ring

/-- CTDA 19.1. Sampling SD of the binomial proportion and the plug-in identity. -/
theorem mcse_proportion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {p : unitInterval} {X : Ω → ℝ}
    (h : HasLaw X (Measure.map Nat.cast (binomial n p)) P) (hX : MemLp X 2 P) :
    variance (fun w => X w / n) P = (p:ℝ)*(1-p)/n ∧
    √((p:ℝ)*(1-p)/n)^2 = (p:ℝ)*(1-p)/n := by
  have hv := (binomial_moments h).2
  have e := variance_affine hX (1/n) 0
  simp only [add_zero, one_div, inv_mul_eq_div] at e
  rw [e,hv,Real.sq_sqrt (div_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (by positivity))]
  exact ⟨by field_simp,rfl⟩

/-- CTDA 22.1. Standardizing canonical scores with Cov(Sⱼ,Sₖ)=τⱼ for j≤k. -/
theorem information_correlation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a/(√a*√b) = √(a/b) := by
  rw [Real.sqrt_div ha.le, div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [congrArg (fun x => x * √b) (Real.sq_sqrt ha.le)]

/- CTDA 23.1–23.3, 23.9–23.11. -/
theorem three_plus_three (p : ℝ) :
    (1-p)^3 + (3*p*(1-p)^2)*(1-p)^3 = (1-p)^3*(1+3*p*(1-p)^2) := by ring

theorem escalation_decreasing {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1) :
    (1-q)^3*(1+3*q*(1-q)^2) < (1-p)^3*(1+3*p*(1-p)^2) := by
  let f := fun x : ℝ => (1-x)^3*(1+3*x*(1-x)^2)
  let g := fun x : ℝ => -3*x*(1-x)^2*(2-x+6*(1-x)^2)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have d := (hasDerivAt_id' x).const_sub 1
    convert (d.pow 3).mul ((((hasDerivAt_id' x).const_mul 3).mul
      (d.pow 2)).const_add 1) using 1
    simp only [g, Pi.pow_apply, Pi.mul_apply]; ring
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g hpq
    (by unfold f; fun_prop) (fun x _ => hd x)
  have h₁ := sub_pos.mpr (hx.2.trans hq)
  have h₂ := hp.trans_lt hx.1
  have h₃ : 0 < 2-x := by linarith
  have hg : g x < 0 := by
    unfold g
    have he : 0 < 3*x*(1-x)^2*(2-x+6*(1-x)^2) := by positivity
    linarith
  rw [e, div_lt_iff₀ (sub_pos.mpr hpq),zero_mul] at hg
  exact sub_neg.mp hg

theorem crm_order {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) (a : ℝ) :
    0 < p ^ exp a ∧ p ^ exp a < q ^ exp a ∧ q ^ exp a < 1 :=
  ⟨rpow_pos_of_pos hp _, rpow_lt_rpow hp.le hpq (exp_pos a),
    rpow_lt_one (hp.trans hpq).le hq (exp_pos a)⟩

theorem closest_level {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ) (φ : ℝ) :
    ∃ j, ∀ i, |p j-φ| ≤ |p i-φ| := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => |p i-φ|) Finset.univ_nonempty
  exact ⟨j,fun i => hj i (Finset.mem_univ i)⟩

theorem unit_mass_split {a b c : ℝ} (hab : a < b) (hbc : b < c) (u v : ℝ) :
    (u+v)/(c-a) = (b-a)/(c-a)*(u/(b-a)) + (c-b)/(c-a)*(v/(c-b)) := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbc
  have h₃ := sub_pos.mpr (hab.trans hbc)
  field_simp

/-- Weighted isotonic least squares with two adjacent levels in the wrong order. -/
theorem isotonic_pool {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (h : v ≤ u)
    {x y : ℝ} (hxy : x ≤ y) :
    let m := (a*u+b*v)/(a+b)
    a*(u-m)^2+b*(v-m)^2 ≤ a*(u-x)^2+b*(v-y)^2 := by
  intro m
  have e : a*u+b*v = m*(a+b) := by unfold m; field_simp
  have hm : m ≤ u := by unfold m; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hp := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hm)) (sub_nonneg.mpr hxy)
  have h₁ := mul_nonneg ha.le (sq_nonneg (x-m))
  have h₂ := mul_nonneg hb.le (sq_nonneg (y-m))
  linear_combination 2*hp + h₁ + h₂ + 2*(y-m)*e

end Series
end
end
