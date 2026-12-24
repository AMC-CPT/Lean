module

public import Series.PK

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory Filter Set

/- PKwR 7.17–7.19, 8.4–8.7. -/
theorem infusion_solution {k : ℝ} (hk : 0 < k) (X R t : ℝ) :
    let y := fun u => X*decay k u + R/k*(1-decay k u)
    y 0 = X ∧ HasDerivAt y (R - k*y t) t := by
  dsimp only
  refine ⟨by simp [decay], ?_⟩
  convert ((decay_deriv k t).const_mul X).add
    (((decay_deriv k t).const_sub 1).const_mul (R/k)) using 1
  field_simp; ring

theorem infusion_absorption {k a : ℝ} (hk : 0 < k) (hne : a ≠ k) (X R D t : ℝ) :
    let y := fun u => X*decay k u + R/k*(1-decay k u) + oral D a k u
    y 0 = X ∧ HasDerivAt y (R + a*D*decay a t - k*y t) t := by
  dsimp only
  refine ⟨by simp [oral, decay], ?_⟩
  convert (infusion_solution hk X R t).2.add (bateman_solution D a k t hne).2 using 1
  ring

theorem metabolite_solution (f D k m V t : ℝ) (h : k ≠ m) :
    let M := oral (f*D) k m
    M 0 = 0 ∧ HasDerivAt M (f*k*(D*decay k t) - m*M t) t ∧
    M t / V = f*k*D/(V*(m-k))*(decay k t - decay m t) := by
  dsimp only
  obtain ⟨hi,hd⟩ := bateman_solution (f*D) k m t h
  refine ⟨hi, ?_, ?_⟩
  · convert hd using 1; ring
  · rw [oral, show m-k = -(k-m) by ring, mul_neg, div_neg, ← div_div]; ring

theorem total_oral_area {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hne : a ≠ k) (D V : ℝ) :
    (∫ x in Ioi (0:ℝ), oral D a k x / V) = D/(k*V) := by
  have ev {r : ℝ} (h : 0 < r) : (∫ x in Ioi (0:ℝ), decay r x) = 1/r := by
    simpa [decay] using auc_tail h 1 0
  have hi {r : ℝ} (h : 0 < r) : IntegrableOn (decay r) (Ioi (0:ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0
  simp only [oral, integral_div, integral_const_mul, integral_sub (hi hk) (hi ha), ev hk, ev ha]
  have hd := sub_ne_zero.mpr hne
  rw [← div_div]; field_simp

theorem metabolite_area_ratio {k m D V W : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hne : k ≠ m) (hd : 0 < D) (hv : 0 < V) (hw : 0 < W) (f : ℝ) :
    (∫ x in Ioi (0:ℝ), oral (f*D) k m x / W) /
      (∫ x in Ioi (0:ℝ), (D/V) * decay k x) = f*(k*V)/(m*W) := by
  rw [total_oral_area hk hm hne, auc_tail hk]
  simp only [decay, mul_zero, exp_zero, mul_one]
  field_simp

/-- PKwR 9.7. C is the extrapolated concentration at time zero. -/
theorem aumc_tail {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (C : ℝ) :
    (∫ x in Ioi t, x * (C * decay k x)) =
      C * decay k t * t / k + C * decay k t / k^2 := by
  have he : Tendsto (decay k) atTop (nhds 0) := by
    unfold decay
    simpa only [Function.comp_def, id_eq, neg_mul] using tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk))
  have hx : Tendsto (fun x => x * decay k x) atTop (nhds 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hk)
    convert h.const_mul (1/k) using 1
    · ext x; simp [decay]; field_simp
    · simp
  let F := fun x => -(x * decay k x / k + decay k x / k^2)
  have hl : Tendsto F atTop (nhds 0) := by
    simpa [F] using ((hx.div_const k).add (he.div_const (k^2))).neg
  have hd (x : ℝ) (_ : x ∈ Ici t) : HasDerivAt F (x*decay k x) x := by
    convert ((((hasDerivAt_id' x).mul (decay_deriv k x)).div_const k).add
      ((decay_deriv k x).div_const (k^2))).neg using 1
    field_simp; ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (g' := fun x => x*decay k x)
    hd (fun x h => mul_nonneg (ht.trans (le_of_lt h)) (exp_pos _).le) hl
  simp_rw [show ∀ x, x*(C*decay k x) = C*(x*decay k x) from fun x => by ring]
  rw [integral_const_mul, h]
  unfold F; ring

theorem bolus_residence {k C : ℝ} (hk : 0 < k) (hc : 0 < C) :
    (∫ x in Ioi (0:ℝ), x * (C * decay k x)) /
      (∫ x in Ioi (0:ℝ), C * decay k x) = 1 / k := by
  rw [aumc_tail hk le_rfl, auc_tail hk]
  simp only [decay, mul_zero, exp_zero, mul_one, zero_div, zero_add]
  field_simp

/- PKwR 13.6, 15.3. Repeated instantaneous doses in one compartment. -/
theorem accumulation_factor {k τ : ℝ} (hk : 0 < k) (ht : 0 < τ) (D : ℝ) :
    HasSum (fun n : ℕ => D * decay k (n * τ)) (D/(1 - decay k τ)) := by
  have e (n : ℕ) : decay k (n*τ) = (decay k τ)^n := by
    rw [decay, decay, ← Real.exp_natCast_mul]; congr 1; ring
  simp_rw [e, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) ht))).mul_left D

theorem loading_recurrence {k τ : ℝ} (hk : 0 < k) (ht : 0 < τ) (X D : ℝ) :
    X * decay k τ + D = X ↔ X = D/(1-decay k τ) := by
  have h : decay k τ < 1 := exp_lt_one_iff.mpr (by nlinarith)
  rw [eq_div_iff (sub_pos.mpr h).ne']
  constructor <;> intro e <;> linarith

theorem interval_area_ss {k τ : ℝ} (hk : 0 < k) (ht : 0 < τ) (D : ℝ) :
    (∫ x in (0:ℝ)..τ, D/(1-decay k τ)*decay k x) =
      ∫ x in Ioi (0:ℝ), D*decay k x := by
  have h : decay k τ < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hn := (sub_pos.mpr h).ne'
  have hd (x : ℝ) : HasDerivAt (fun u => decay k u / (-k)) (decay k x) x := by
    convert (decay_deriv k x).div_const (-k) using 1; field_simp
  rw [intervalIntegral.integral_const_mul, ftc_eval (f := decay k)
    (by unfold decay; fun_prop) (fun x _ => hd x), auc_tail hk,
    show decay k 0 = 1 by simp [decay]]
  field_simp; ring

end Series
end
end
