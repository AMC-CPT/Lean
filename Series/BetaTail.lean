module

public import Series.Beta

@[expose] public section
noncomputable section
namespace Series

open Real ProbabilityTheory MeasureTheory Set

/-- SciCompR 7.4. The values of the density at the endpoints do not enter the integral. -/
theorem beta_cdf_integral {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    cdf (betaMeasure a b) y = ∫ t in (0:ℝ)..y, t^(a-1)*(1-t)^(b-1)/beta a b := by
  let _ := isProbabilityMeasureBeta ha hb
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic,
    beta_density ha hb, intervalIntegral.integral_of_le hy,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hn : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  by_cases hp : 0 < x
  · by_cases he : x ≤ y
    · have hx' := lt_of_le_of_ne (he.trans hy') hx
      simp [indicator, hp, he, betaPDFReal, hx', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · simp [indicator, he]
  · simp [indicator, betaPDFReal, hp]

/-- Tail from a+1 through a+b+1 successes. -/
def binomTail (a b : ℕ) (y : ℝ) :=
  let n := a+b+1
  ∑ i ∈ Finset.range (b+1), (n.choose (a+i+1) : ℝ)*y^(a+i+1)*(1-y)^(n-(a+i+1))

theorem binom_tail_derivative (a b : ℕ) (x : ℝ) :
    let n := a+b+1
    HasDerivAt (binomTail a b) ((n.choose (a+1):ℝ)*(a+1)*x^a*(1-x)^b) x := by
  intro n
  let F (i : ℕ) := (n.choose (a+i+1) : ℝ)*((a+i+1:ℕ):ℝ)*x^(a+i)*(1-x)^(n-(a+i+1))
  let B (i : ℕ) (y : ℝ) := (n.choose (a+i+1) : ℝ)*y^(a+i+1)*(1-y)^(n-(a+i+1))
  have hd (i : ℕ) : HasDerivAt (B i) (F i - F (i+1)) x := by
    let k := a+i+1
    have he : (n.choose (k+1):ℝ)*((k+1:ℕ):ℝ) = n.choose k * ((n-k:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    convert (((hasDerivAt_id' x).pow k).const_mul (n.choose k:ℝ)).mul
      (((hasDerivAt_id' x).const_sub 1).pow (n-k)) using 1
    · unfold F
      rw [show a+(i+1) = k by unfold k; omega, he]
      simp only [Pi.pow_apply, k, Nat.add_sub_cancel, Nat.sub_sub]
      ring
  have h := HasDerivAt.fun_sum (u := Finset.range (b+1)) (A := B)
    (A' := fun i => F i - F (i+1)) (fun i _ => hd i)
  have hz : F (b+1) = 0 := by
    simp only [F, Nat.choose_eq_zero_of_lt (show n < a+(b+1)+1 by unfold n; omega)]
    simp
  rw [Finset.sum_range_sub', hz, sub_zero] at h
  have h0 : F 0 = (n.choose (a+1):ℝ)*(a+1)*x^a*(1-x)^b := by
    simp [F,show n-(a+1) = b by unfold n; omega]
  rw [h0] at h
  exact h

theorem beta_integer_factor (a b : ℕ) :
    1 / beta (a+1) (b+1) = ((a+b+1).choose (a+1) : ℝ) * (a+1) := by
  rw [beta, show (a:ℝ)+1+(b+1) = ((a+b+1:ℕ):ℝ)+1 by push_cast; ring,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  have he := Nat.choose_mul_factorial_mul_factorial (n := a+b+1) (k := a+1) (by omega)
  rw [show a+b+1-(a+1) = b by omega, Nat.factorial_succ a] at he
  have h : (((a+b+1).choose (a+1):ℝ)*((a+1)*(a.factorial:ℝ)))*b.factorial =
      ((a+b+1).factorial:ℝ) := by exact_mod_cast he
  field_simp
  linarith

/-- Positive integer shapes, with the full closed interval of CDF arguments. -/
theorem beta_binomial_tail (a b : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    cdf (betaMeasure (a+1) (b+1)) y = binomTail a b y := by
  rw [beta_cdf_integral (by positivity) (by positivity) hy hy']
  simp only [add_sub_cancel_right, rpow_natCast]
  have hd (x : ℝ) : HasDerivAt (binomTail a b) (x^a*(1-x)^b / beta (a+1) (b+1)) x := by
    rw [div_eq_mul_one_div, beta_integer_factor]
    convert binom_tail_derivative a b x using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  have h : binomTail a b 0 = 0 := by
    unfold binomTail
    exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega : a+i+1 ≠ 0), mul_zero, zero_mul]
  rw [h,sub_zero]

end Series
end
end
