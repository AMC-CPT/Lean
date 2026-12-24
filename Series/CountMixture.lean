module

public import Series.Counts
public import Series.Gamma

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory Set

/- PMx 20.3–20.4. Allow any positive real shape. -/
def countKernel (y : ℕ) (x : ℝ) :=
  exp (-(max x 0)) * (max x 0)^y / y.factorial

theorem poisson_total (x : ℝ) : HasSum (fun y : ℕ => countKernel y x) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp (max x 0)).mul_left (exp (-(max x 0))) using 1
  · ext n; simp [countKernel, mul_div_assoc]
  · rw [← Real.exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero]

/-- Mixing over any probability distribution yields normalized masses. -/
theorem count_mixture_total (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasSum (fun y : ℕ => ∫ x, countKernel y x ∂μ) 1 := by
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := countKernel)
    (f := fun _ => 1) countKernel
    (fun y => by unfold countKernel; fun_prop)
    (fun y => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ countKernel y x by unfold countKernel; positivity)])
    (ae_of_all _ fun x => (poisson_total x).summable)
    (by simp_rw [(poisson_total _).tsum_eq]; exact integrable_const _)
    (ae_of_all _ poisson_total)
  simpa using h

variable {m r : ℝ}

theorem poisson_gamma_identity (hm : 0 < m) (hr : 0 < r) (y : ℕ) :
    (∫ x, countKernel y x ∂gammaMeasure r (r/m)) = nbMass m r y := by
  have ha : 0 < (y:ℝ)+r := by positivity
  have hb : 0 < r/m + 1 := by positivity
  rw [gamma_density hr (div_pos hr hm)]
  have h : (∫ x in Ioi (0:ℝ), x^(r-1)*exp (-(r/m*x))*countKernel y x) =
      (1/(r/m+1))^((y:ℝ)+r)*Gamma (y+r)/y.factorial := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' := mem_Ioi.mp hx
    dsimp only
    rw [countKernel,max_eq_left hx'.le, show (y:ℝ)+r-1 = y+(r-1) by ring,
      rpow_add hx',rpow_natCast,show -((r/m+1)*x) = -(r/m*x)+ -x by ring,exp_add]
    ring
  rw [h, rpow_add (by positivity),rpow_natCast,nbMass,Gamma_nat_eq_factorial,
    show 1/(r/m+1) = m/(r+m) by field_simp,
    show r/(r+m) = r/m*(m/(r+m)) by field_simp,
    Real.mul_rpow (by positivity) (by positivity)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem nb_normalized (hm : 0 < m) (hr : 0 < r) : HasSum (nbMass m r) 1 := by
  have := isProbabilityMeasure_gammaMeasure hr (div_pos hr hm)
  have h := count_mixture_total (gammaMeasure r (r/m))
  simp_rw [poisson_gamma_identity hm hr] at h
  exact h

theorem nb_size_bias (hm : 0 < m) (hr : 0 < r) (y : ℕ) :
    ((y:ℝ)+1)*nbMass m r (y+1) = m * nbMass (m*(r+1)/r) (r+1) y := by
  have h₁ : (r+1)/(r+1+m*(r+1)/r) = r/(r+m) := by field_simp
  have h₂ : (m*(r+1)/r)/(r+1+m*(r+1)/r) = m/(r+m) := by field_simp
  rw [nbMass,nbMass,h₁,h₂,rpow_add (by positivity),rpow_one,pow_succ,
    Nat.cast_add,Nat.cast_one,show (y:ℝ)+1+r = y+(r+1) by ring,
    Gamma_add_one (show (y:ℝ)+1 ≠ 0 by positivity),Gamma_add_one hr.ne']
  have h₃ := Gamma_pos_of_pos (show 0 < (y:ℝ)+1 by positivity)
  have h₄ := Gamma_pos_of_pos hr
  field_simp

theorem nb_mean (hm : 0 < m) (hr : 0 < r) :
    HasSum (fun y : ℕ => (y:ℝ)*nbMass m r y) m := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Nat.cast_add,Nat.cast_one,nb_size_bias hm hr,Finset.sum_range_one,
    Nat.cast_zero,zero_mul,sub_zero]
  simpa using (nb_normalized (show 0 < m*(r+1)/r by positivity)
    (show 0 < r+1 by positivity)).mul_left m

theorem nb_factorial_moment (hm : 0 < m) (hr : 0 < r) :
    HasSum (fun y : ℕ => ((y:ℝ)-1)*(y*nbMass m r y)) (m*(m*(r+1)/r)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,nb_size_bias hm hr,
    Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  refine ((nb_mean (show 0 < m*(r+1)/r by positivity)
    (show 0 < r+1 by positivity)).mul_left m).congr_fun (fun y => ?_)
  ring

theorem nb_variance (hm : 0 < m) (hr : 0 < r) :
    HasSum (fun y : ℕ => ((y:ℝ)-m)^2*nbMass m r y) (m+m^2/r) := by
  have h := ((nb_factorial_moment hm hr).add
    ((nb_mean hm hr).mul_left (1-2*m))).add ((nb_normalized hm hr).mul_left (m^2))
  rw [show m+m^2/r = m*(m*(r+1)/r)+(1-2*m)*m+m^2*1 by field_simp; ring]
  exact h.congr_fun (fun y => by ring)

end Series
end
end
