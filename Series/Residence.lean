module

public import Series.Compartments
public import Series.PKExposure

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory Set

/- PKwR 7.13–7.14, 9.3–9.9. -/
theorem decay_time_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => x*decay r x) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), x*decay r x) = 1/r^2 := by
  have h : (∫ x in Ioi (0:ℝ), x*decay r x) = 1/r^2 := by
    simpa [decay] using aumc_tail hr (le_refl 0) 1
  refine ⟨?_,h⟩
  by_contra h₀
  exact (show 1/r^2 ≠ 0 by positivity) (h.symm.trans (integral_undef h₀))

theorem oral_first_moment {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hne : a ≠ k) (D V : ℝ) :
    (∫ x in Ioi (0:ℝ), x * (oral D a k x / V)) = D/(k*V)*(1/k+1/a) := by
  have hd := sub_ne_zero.mpr hne
  have e (x : ℝ) : x * (oral D a k x / V) =
      (D*a/(a-k)/V)*(x*decay k x-x*decay a x) := by unfold oral; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub (decay_time_integral hk).1
    (decay_time_integral ha).1, (decay_time_integral hk).2, (decay_time_integral ha).2]
  by_cases hv : V = 0
  · simp [hv]
  field_simp; ring

theorem mean_absorption_time {a k D V : ℝ} (ha : 0 < a) (hk : 0 < k) (hne : a ≠ k)
    (hd : 0 < D) (hv : 0 < V) :
    (∫ x in Ioi (0:ℝ), x * (oral D a k x / V)) /
      (∫ x in Ioi (0:ℝ), oral D a k x / V) -
    (∫ x in Ioi (0:ℝ), x * (D/V * decay k x)) /
      (∫ x in Ioi (0:ℝ), D/V * decay k x) = 1/a := by
  rw [oral_first_moment ha hk hne, total_oral_area ha hk hne,
    bolus_residence hk (div_pos hd hv),mul_div_cancel_left₀ _ (by positivity),add_sub_cancel_left]

theorem central_moments {α β : ℝ} (hb : 0 < β) (h : β < α) (D V c : ℝ) :
    (∫ x in Ioi (0:ℝ), central D α β c x / V) = D*c/(V*(α*β)) ∧
    (∫ x in Ioi (0:ℝ), x*(central D α β c x / V)) =
      D*(c*(α+β)-α*β)/(V*(α*β)^2) := by
  have ha := hb.trans h
  have hd := sub_pos.mpr h
  by_cases hv : V = 0
  · simp [hv]
  have hi {r : ℝ} (hr : 0 < r) (C : ℝ) : IntegrableOn (fun x => C*decay r x) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul C
  simp_rw [central_concentration]
  constructor
  · rw [integral_add (hi ha _) (hi hb _),auc_tail ha,auc_tail hb]
    simp only [decay,mul_zero,exp_zero,mul_one]
    field_simp; ring
  · have e (x A B : ℝ) : x*(A*decay α x+B*decay β x) =
        A*(x*decay α x)+B*(x*decay β x) := by ring
    simp_rw [e]
    rw [integral_add ((decay_time_integral ha).1.const_mul _)
      ((decay_time_integral hb).1.const_mul _),integral_const_mul,integral_const_mul,
      (decay_time_integral ha).2,(decay_time_integral hb).2]
    field_simp; ring

theorem two_pool_volumes {α β a b c D V : ℝ} (hb : 0 < β) (h : β < α)
    (hs : α+β = a+b+c) (hp : α*β = a*c)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < D) (hv : 0 < V) :
    let area := ∫ x in Ioi (0:ℝ), central D α β c x / V
    let moment := ∫ x in Ioi (0:ℝ), x*(central D α β c x / V)
    D/area = a*V ∧ D/(β*area) = a*V/β ∧ D*moment/area^2 = V*(1+b/c) := by
  dsimp only
  rw [(central_moments hb h D V c).1,(central_moments hb h D V c).2,hs,hp]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

theorem normalized_curve {C : ℝ → ℝ} {A : ℝ} (ha : 0 < A)
    (h : (∫ t in Ioi (0:ℝ), C t) = A) :
    (∫ t in Ioi (0:ℝ), C t/A) = 1 ∧
    (∫ t in Ioi (0:ℝ), t*(C t/A)) = (∫ t in Ioi (0:ℝ), t*C t)/A := by
  simp only [← mul_div_assoc,integral_div,h,div_self ha.ne',and_self]

theorem extrapolated_fraction {observed C k : ℝ}
    (ho : 0 < observed) (hc : 0 ≤ C) (hk : 0 < k) :
    0 ≤ C/k/(observed+C/k)*100 ∧ C/k/(observed+C/k)*100 < 100 := by
  have hl := (div_lt_one (show 0 < observed+C/k by positivity)).mpr
    (show C/k < observed+C/k by linarith)
  exact ⟨by positivity, by linarith⟩

end Series
end
end
