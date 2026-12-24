module

public import Series.Inference

@[expose] public section
noncomputable section
namespace Series

open Real Filter

open scoped Topology

/- CTDA 9.9–9.14. Profile likelihood with an estimated variance. -/
theorem t_likelihood_ratio {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (a : ℝ)
    (hq : 0 < ∑ i, (x i - (∑ j, x j)/n)^2) :
    let m := (∑ i, x i)/n
    let Q := ∑ i, (x i-m)^2
    let U := ∑ i, (x i-a)^2
    let t := (m-a)/√(Q/((n:ℝ)-1)/n)
    exp (-(normalCost n U (U/n) - normalCost n Q (Q/n))/2) =
      (1+t^2/((n:ℝ)-1))^(-(n:ℝ)/2) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have := sub_pos.mpr hn'
  dsimp only
  have e := normal_mean_lr hn x a hq
  dsimp only at e
  rw [e,rpow_def_of_pos (by positivity)]
  congr 1; ring

theorem lr_cutoff_order {n d x y : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    n*log (1+x/d) ≤ n*log (1+y/d) ↔ x ≤ y := by
  rw [mul_le_mul_iff_right₀ hn, Real.log_le_log_iff (by positivity) (by positivity),
    add_le_add_iff_left,div_le_div_iff_of_pos_right hd]

theorem profile_bounds {n d x : ℝ} (hn : 0 < n) (hd : 0 < d) (hx : 0 ≤ x) :
    n*x/(d+x) ≤ n*log (1+x/d) ∧ n*log (1+x/d) ≤ n*x/d := by
  have u : 0 < 1+x/d := by positivity
  have hl := log_le_sub_one_of_pos (inv_pos.mpr u)
  rw [log_inv,show (1+x/d)⁻¹ = d/(d+x) by field_simp] at hl
  have h : x/(d+x) ≤ log (1+x/d) := by
    rw [show x/(d+x) = 1-d/(d+x) by field_simp; ring]
    linarith
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h hn.le, mul_le_mul_of_nonneg_left
    (by linarith [log_le_sub_one_of_pos u]) hn.le⟩

/-- The input may be a changing critical value, e.g. q times an F quantile
    whose convergence is established separately. -/
theorem profile_limit {x : ℕ → ℝ} {c : ℝ} (p : ℝ) (hx : Tendsto x atTop (𝓝 c))
    (hn : ∀ᶠ n in atTop, 0 ≤ x n) :
    Tendsto (fun n : ℕ => n*log (1+x n/((n:ℝ)-p))) atTop (𝓝 c) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lim {z : ℕ → ℝ} {a : ℝ} (hz : Tendsto z atTop (𝓝 a)) :
      Tendsto (fun n : ℕ => n*x n/((n:ℝ)-p+z n)) atTop (𝓝 c) := by
    have h := hx.div (tendsto_const_nhds (x := (1:ℝ)) |>.add
      ((hz.sub_const p).div_atTop hN)) (by norm_num)
    simp only [add_zero,div_one] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n h₀
    rw [Pi.div_apply,show 1+(z n-p)/n = ((n:ℝ)-p+z n)/n by field_simp; ring,
      div_div_eq_mul_div,mul_comm]
  have b : ∀ᶠ n : ℕ in atTop, n*x n/((n:ℝ)-p+x n) ≤ n*log (1+x n/((n:ℝ)-p)) ∧
      n*log (1+x n/((n:ℝ)-p)) ≤ n*x n/((n:ℝ)-p) := by
    filter_upwards [hn,hN.eventually (eventually_gt_atTop 0),
      hN.eventually (eventually_gt_atTop p)] with n h h₁ h₂
    exact profile_bounds h₁ (sub_pos.mpr h₂) h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim hx)
    (by simpa using lim (tendsto_const_nhds (x := (0:ℝ)))) (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

theorem profile_fixed_limit (p : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (n:ℝ)/2*log (1+c/((n:ℝ)-p))) atTop (𝓝 (c/2)) := by
  have h := profile_limit p (tendsto_const_nhds (x := c)) (.of_forall fun _ => hc)
  exact (h.div_const 2).congr' (.of_forall fun _ => by ring)

end Series
end
end
