module

public import SumDeviations

@[expose] public section
noncomputable section
namespace Series

open MeasureTheory ProbabilityTheory

/-- 01. CTDA ch06-estimation, lines 34–36. -/
theorem centered_ss_shift {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) :
    ∑ i, (x i - a)^2 =
      ∑ i, (x i - (∑ j, x j) / n)^2 + n * ((∑ j, x j) / n - a)^2 := by
  let m := (∑ j, x j) / n
  have h : ∑ i, (x i - m) = 0 := sum_deviations hn x
  have e (i : Fin n) :
      (x i - a)^2 = (x i - m)^2 + 2 * (m - a) * (x i - m) + (m - a)^2 := by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  simp [m]

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X Y : Ω → ℝ}

/-- 02. CTDA 5.1. -/
theorem expect_affine (h : Integrable X P) (a b : ℝ) :
    ∫ ω, (a * X ω + b) ∂P = a * (∫ ω, X ω ∂P) + b := by
  rw [integral_add (h.const_mul a) (integrable_const b), integral_const_mul]
  simp

/-- 03. CTDA 5.2. -/
theorem variance_shortcut (h : MemLp X 2 P) :
    variance X P = (∫ ω, (X ω)^2 ∂P) - (∫ ω, X ω ∂P)^2 :=
  variance_eq_sub h

/-- 04. CTDA 5.3. -/
theorem variance_affine (h : MemLp X 2 P) (a b : ℝ) :
    variance (fun ω => a * X ω + b) P = a^2 * variance X P := by
  rw [variance_add_const (h.const_mul a).aestronglyMeasurable, variance_const_mul]

/-- 05. CTDA 5.4. No independence assumption. -/
theorem expect_affine_pair (hx : Integrable X P) (hy : Integrable Y P) (a b c : ℝ) :
    ∫ ω, (a * X ω + b * Y ω + c) ∂P =
      a * (∫ ω, X ω ∂P) + b * (∫ ω, Y ω ∂P) + c := by
  rw [integral_add (f := fun ω => a * X ω + b * Y ω) ((hx.const_mul a).add (hy.const_mul b)) (integrable_const c),
    integral_add (hx.const_mul a) (hy.const_mul b), integral_const_mul, integral_const_mul]
  simp

/-- 06. CTDA 5.5. -/
theorem variance_affine_pair (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (a b c : ℝ) :
    variance (fun ω => a * X ω + b * Y ω + c) P =
      a^2 * variance X P + b^2 * variance Y P + 2*a*b*covariance X Y P := by
  rw [variance_add_const (X := fun ω => a * X ω + b * Y ω) ((hx.const_mul a).add (hy.const_mul b)).aestronglyMeasurable]
  change variance ((fun ω => a * X ω) + (fun ω => b * Y ω)) P = _
  rw [variance_add (hx.const_mul a) (hy.const_mul b), variance_const_mul,
    variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  ring

end Moments

/-- 07. SciCompR 2.5. The endpoint r = n is included. -/
theorem pascal_textbook {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    n.choose r = (n-1).choose (r-1) + (n-1).choose r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact Nat.choose_succ_succ' k j

/-- 08. SciCompR 9.6(4). -/
theorem trace_cycle_two {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) : (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

/- 09–10. PKwR 8.1 and 7.1. a = k₁₀, b = k₁₂, c = k₂₁.
   The decay rates are positive. The poles have the opposite sign. -/
def discr (a b c : ℝ) := (a+b+c)^2 - 4*a*c
def fast (a b c : ℝ) := (a+b+c + Real.sqrt (discr a b c)) / 2
def slow (a b c : ℝ) := (a+b+c - Real.sqrt (discr a b c)) / 2

variable {a b c : ℝ}

theorem two_comp_discriminant (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    discr a b c = (a-c)^2 + b^2 + 2*b*(a+c) ∧ 0 ≤ discr a b c ∧
    (discr a b c = 0 ↔ b = 0 ∧ a = c) := by
  have e : discr a b c = (a-c)^2 + b^2 + 2*b*(a+c) := by unfold discr; ring
  rw [e]
  have h : 0 ≤ 2*b*(a+c) := by positivity
  refine ⟨rfl, by positivity, ?_⟩
  constructor
  · intro hz
    exact ⟨by nlinarith [sq_nonneg (a-c)], by nlinarith [sq_nonneg b]⟩
  · rintro ⟨rfl, rfl⟩
    ring

theorem two_comp_roots (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    0 < slow a b c ∧ slow a b c ≤ fast a b c ∧
    slow a b c + fast a b c = a+b+c ∧ slow a b c * fast a b c = a*c ∧
    (slow a b c = fast a b c ↔ b = 0 ∧ a = c) := by
  obtain ⟨_, hd, he⟩ := two_comp_discriminant ha hb hc
  have hs := Real.sq_sqrt hd
  have hp := Real.sqrt_nonneg (discr a b c)
  have ht : Real.sqrt (discr a b c) ^ 2 = (a+b+c)^2 - 4*a*c := hs
  unfold fast slow
  refine ⟨?_, by linarith, by ring, by nlinarith, ?_⟩
  · nlinarith [mul_pos ha hc]
  rw [← he]
  constructor
  · intro h
    have hz : Real.sqrt (discr a b c) = 0 := by linarith
    rw [← hs, hz]; norm_num
  · intro h; rw [h, Real.sqrt_zero]; ring

theorem laplace_factor (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (s : ℝ) :
    s^2 + (a+b+c)*s + a*c = (s + slow a b c) * (s + fast a b c) := by
  obtain ⟨_, _, hs, hp, _⟩ := two_comp_roots ha hb hc
  rw [← hs, ← hp]; ring

theorem two_comp_interlace (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    slow a b c < a ∧ a < fast a b c ∧ slow a b c < c ∧ c < fast a b c := by
  have ho := (two_comp_roots ha hb.le hc).2.1
  have hi (x : ℝ) (h : x^2 - (a+b+c)*x + a*c < 0) :
      slow a b c < x ∧ x < fast a b c := by
    have hp : (-x + slow a b c)*(-x + fast a b c) < 0 := by
      rw [← laplace_factor ha hb.le hc]; nlinarith
    rcases mul_neg_iff.mp hp with h' | h' <;> constructor <;> linarith
  exact ⟨(hi a (by nlinarith [mul_pos ha hb])).1,
    (hi a (by nlinarith [mul_pos ha hb])).2, hi c (by nlinarith [mul_pos hb hc])⟩

/-- 11. PKwR 16.4. -/
theorem emax_half (E K : ℝ) (h : 0 < K) : E*K/(K+K) = E/2 := by
  field_simp; ring

theorem baseline_half (B E K : ℝ) (h : 0 < K) : B + E*K/(K+K) = B + E/2 := by
  rw [emax_half E K h]

theorem inhibitory_half (B E K : ℝ) (h : 0 < K) : B - E*K/(K+K) = B - E/2 := by
  rw [emax_half E K h]

/-- 12. PMx ch13-rpt, lines 341–344. -/
theorem permutation_p_bounds {r B : ℕ} (h : r ≤ B) :
    1 / ((B:ℝ) + 1) ≤ ((r:ℝ) + 1) / (B + 1) ∧ ((r:ℝ) + 1) / (B + 1) ≤ 1 := by
  have hr : (r:ℝ) ≤ B := by exact_mod_cast h
  constructor
  · exact div_le_div_of_nonneg_right (by simp) (by positivity)
  · exact (div_le_one (by positivity)).mpr (by linarith)

end Series
end
end
