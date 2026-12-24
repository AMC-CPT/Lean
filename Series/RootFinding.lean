module

public import Series.Expansions

@[expose] public section
noncomputable section
namespace Series

open Filter Set Real

open scoped Topology

/- SciCompR 12.1. Width after i bisections. -/
theorem bisection_width {w : ℕ → ℝ} (halves : ∀ i, w (i+1) = w i/2) (i : ℕ) :
    w i = w 0/2^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [halves,ih,pow_succ,div_div]

theorem bisection_tolerance {w : ℕ → ℝ} (hw : 0 < w 0)
    (halves : ∀ i, w (i+1) = w i/2) (i : ℕ) {ε : ℝ} (he : 0 < ε) :
    w i < ε ↔ logb 2 (w 0/ε) < (i:ℝ) := by
  rw [bisection_width halves,logb_lt_iff_lt_rpow (by norm_num) (by positivity),
    Real.rpow_natCast,div_lt_iff₀ (by positivity),div_lt_iff₀ he,mul_comm ε]

/- Local Newton theorem. Work on a closed neighborhood of a simple zero. -/
variable {f d : ℝ → ℝ} {a R m K : ℝ}

theorem newton_error_bound (hz : f a = 0) (hm : 0 < m) (hk : 0 ≤ K)
    (df : ∀ t, |t-a| ≤ R → HasDerivAt f (d t) t)
    (lower : ∀ t, |t-a| ≤ R → m ≤ |d t|)
    (lip : ∀ t u, |t-a| ≤ R → |u-a| ≤ R → |d t-d u| ≤ K*|t-u|)
    {x : ℝ} (hx : |x-a| ≤ R) :
    |(x-f x/d x)-a| ≤ K/m * |x-a|^2 := by
  have hu (t) (h : t ∈ uIcc a x) := (abs_sub_left_of_mem_uIcc h).trans hx
  have hd (t) (h : t ∈ uIcc a x) : HasDerivWithinAt
      (fun t => f t - t*d x) (d t - d x) (uIcc a x) t := by
    exact ((df t (hu t h)).sub (by simpa using (hasDerivAt_id' t).mul_const (d x) :
      HasDerivAt (fun z => z*d x) (d x) t)).hasDerivWithinAt
  have he (t) (h : t ∈ uIcc a x) : ‖d t-d x‖ ≤ K*|x-a| := by
    rw [Real.norm_eq_abs]
    exact (lip t x (hu t h) hx).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_sub_comm]; exact abs_sub_right_of_mem_uIcc h) hk)
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (convex_uIcc a x) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,hz] at b
  have hn := abs_pos.mp (hm.trans_le (lower x hx))
  rw [show x-f x/d x-a = -(f x-x*d x-(0-a*d x))/d x by field_simp; ring,
    abs_div,abs_neg,show K/m*|x-a|^2 = K*|x-a| * |x-a|/m by ring]
  exact (div_le_div_of_nonneg_right b (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) hm (lower x hx))

theorem quadratic_iteration {x : ℕ → ℝ} {C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hs : C*R < 1) (h₀ : |x 0-a| ≤ R)
    (step : ∀ i, |x i-a| ≤ R → |x (i+1)-a| ≤ C*|x i-a|^2) :
    (∀ i, |x i-a| ≤ (C*R)^i*R) ∧ Tendsto x atTop (𝓝 a) := by
  have hn : 0 ≤ C*R := by positivity
  have hb (i) : |x i-a| ≤ (C*R)^i*R := by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      have hu := ih.trans (mul_le_of_le_one_left hR.le (pow_le_one₀ hn hs.le))
      refine (step i hu).trans ?_
      rw [pow_two,← mul_assoc,pow_succ',mul_assoc (C*R)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu hC) ih (abs_nonneg _) hn
  refine ⟨hb,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simp only [Real.dist_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hn hs).mul_const R)
    (fun i => abs_nonneg _) hb

theorem newton_converges (hz : f a = 0) (hm : 0 < m) (hk : 0 ≤ K)
    (df : ∀ t, |t-a| ≤ R → HasDerivAt f (d t) t)
    (lower : ∀ t, |t-a| ≤ R → m ≤ |d t|)
    (lip : ∀ t u, |t-a| ≤ R → |u-a| ≤ R → |d t-d u| ≤ K*|t-u|)
    (hR : 0 < R) (small : K/m*R < 1)
    {x : ℕ → ℝ} (init : |x 0-a| ≤ R) (step : ∀ i, x (i+1) = x i - f (x i)/d (x i)) :
    (∀ i, |x i-a| ≤ (K/m*R)^i*R) ∧ Tendsto x atTop (𝓝 a) := by
  refine quadratic_iteration hR (by positivity) small init fun i hi => ?_
  rw [step]
  exact newton_error_bound hz hm hk df lower lip hi

end Series
end
end
