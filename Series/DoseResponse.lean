module

public import Series.PK

@[expose] public section
noncomputable section
namespace Series

open Real

/- PKwR 5.9, 6.1, 6.4, 6.6, 6.9–6.10, 6.14. -/
theorem dose_power_bounds {r θ : ℝ} (hr : 1 < r) (ht : 0 < θ) (b : ℝ) :
    (1/θ ≤ r^(b-1) ∧ r^(b-1) ≤ θ) ↔
    (1 - log θ / log r ≤ b ∧ b ≤ 1 + log θ / log r) := by
  have h := log_pos hr
  have hp : 0 < r := by linarith
  have hx := rpow_pos_of_pos hp (b-1)
  rw [← log_le_log_iff (by positivity) hx, ← log_le_log_iff hx ht, log_rpow hp,
    one_div, log_inv, sub_le_comm, le_div_iff₀ h, ← sub_le_iff_le_add', le_div_iff₀ h]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem dissolution_solution (K S X t : ℝ) :
    let y := fun u => S + (X-S)*decay K u
    y 0 = X ∧ HasDerivAt y (K*(S-y t)) t := by
  dsimp only
  refine ⟨by simp [decay],?_⟩
  convert (((decay_deriv K t).const_mul (X-S)).const_add S) using 1; ring

theorem binding_fraction {B K C : ℝ} (hb : 0 ≤ B) (hk : 0 < K) (hc : 0 < C) :
    let f := C/(C+B*C/(K+C))
    f = (K+C)/(K+C+B) ∧ 0 < f ∧ f ≤ 1 := by
  dsimp only
  have h : C/(C+B*C/(K+C)) = (K+C)/(K+C+B) := by field_simp
  rw [h]
  exact ⟨rfl, by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem intrinsic_clearance {K M C : ℝ} (hk : 0 < K) (hm : 0 < M) (hc : 0 < C) :
    (M*C/(K+C))/C = M/(K+C) ∧ M/(K+C) < M/K := by
  exact ⟨by field_simp, div_lt_div_of_pos_left hm hk (by linarith)⟩

theorem extraction_order {R : ℝ} (hr : 0 < R) :
    R/(1+R) < 1 - exp (-R) ∧ 1 - exp (-R) < 1 := by
  rw [exp_neg]
  have h : (exp R)⁻¹ < (1+R)⁻¹ :=
    by
      rw [← one_div, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.add_one_lt_exp hr.ne'])
  have he : 1-R/(1+R) = (1+R)⁻¹ := by field_simp; ring
  exact ⟨by linarith, sub_lt_self _ (by positivity)⟩

theorem renal_adjustment {f r : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hr' : r ≤ 1) :
    r ≤ (1-f)+f*r ∧ (1-f)+f*r ≤ 1 := by
  constructor <;> nlinarith

/- PKwR 13.1, 13.2, 13.5. -/
theorem target_ratio {s D : ℝ} (hs : 0 < s) (hd : 0 < D) (C : ℝ) :
    s*(D*(C/(s*D))) = C := by field_simp

theorem two_point_mm {K M x y d e : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < K)
    (h₁ : d = M*x/(K+x)) (h₂ : e = M*y/(K+y)) (hne : d/x ≠ e/y) :
    K = (e-d)/(d/x-e/y) ∧ M = d*(K+x)/x := by
  have a : M = d*(K+x)/x := by rw [h₁]; field_simp
  have b : M = e*(K+y)/y := by rw [h₂]; field_simp
  refine ⟨?_,a⟩
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  have h := a.symm.trans b
  field_simp at h ⊢
  linarith

theorem maintenance_rate {CL τ : ℝ} (hc : 0 < CL) (ht : 0 < τ) (D C : ℝ) :
    D / CL / τ = C ↔ D = C*CL*τ := by
  rw [div_eq_iff ht.ne', div_eq_iff hc.ne', mul_right_comm]

/- PKwR 16.1, 16.3, 16.8–16.10. -/
theorem occupancy {L K R : ℝ} (hl : 0 ≤ L) (hk : 0 < K) (hr : 0 < R) (B : ℝ)
    (h : K*B = (R-B)*L) : B/R = L/(K+L) := by
  rw [div_eq_div_iff hr.ne' (by positivity)]; nlinarith

theorem competitor_half {A I : ℝ} (ha : 0 < A) (hi : 0 < I) (x : ℝ) (hx : 0 ≤ x) :
    A/(1+A+x/I) = (A/(1+A))/2 ↔ I = x/(1+A) := by
  rw [div_eq_div_iff (by positivity) (by norm_num),eq_div_iff (by positivity)]
  field_simp
  constructor <;> intro h <;> linarith

theorem competitive_shift {K B C : ℝ} (hk : 0 < K) (hb : 0 < B) (hc : 0 ≤ C) (E : ℝ) :
    let A := K*(1+C/B)
    E*A/(K*(1+C/B)+A) = E/2 := by
  dsimp only; field_simp; ring

theorem schild_line {C K : ℝ} (hc : 0 < C) (hk : 0 < K) :
    logb 10 ((1+C/K)-1) = logb 10 C - logb 10 K := by
  rw [add_sub_cancel_left, logb_div hc.ne' hk.ne']

theorem dose_ratio_bounds {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1 ≤ (1+x)/(1+a*x) ∧ (1+x)/(1+a*x) ≤ 1+x := by
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨by nlinarith, by nlinarith [show 0 ≤ (1+x)*(a*x) by positivity]⟩

/- PKwR 17.1–17.4, 17.7–17.9. -/
theorem turnover_relaxation {k : ℝ} (hk : 0 < k) (I X t : ℝ) :
    let y := fun u => I/k + (X-I/k)*decay k u
    y 0 = X ∧ HasDerivAt y (I-k*y t) t := by
  dsimp only
  refine ⟨by simp [decay],?_⟩
  convert (((decay_deriv k t).const_mul (X-I/k)).const_add (I/k)) using 1
  field_simp; ring

theorem turnover_equilibria {k i s : ℝ} (hk : 0 < k) (hi : i < 1) (hs : 0 ≤ s) (I : ℝ) :
    I*(1-i)/k = I/k*(1-i) ∧ I/(k*(1-i)) = (I/k)/(1-i) ∧
    I*(1+s)/k = I/k*(1+s) ∧ I/(k*(1+s)) = (I/k)/(1+s) := by
  have h := sub_pos.mpr hi
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp

theorem stasis_threshold {C g K M N : ℝ} (hc : 0 ≤ C) (hk : 0 < K) (hg : g < M)
    (hn : 0 < N) :
    (g*N - M*C/(K+C)*N = 0 ↔ C = K*g/(M-g)) ∧
    (g*N - M*C/(K+C)*N < 0 ↔ K*g/(M-g) < C) := by
  have neg (x : ℝ) : x*N < 0 ↔ x < 0 := by
    conv_lhs => rhs; rw [← zero_mul N]
    exact mul_lt_mul_iff_left₀ hn
  rw [← sub_mul, mul_eq_zero, or_iff_left hn.ne', sub_eq_zero, eq_div_iff (by positivity),
    eq_div_iff (sub_pos.mpr hg).ne', neg, sub_neg,
    lt_div_iff₀ (by positivity), div_lt_iff₀ (sub_pos.mpr hg)]
  constructor <;> constructor <;> intro h <;> nlinarith

end Series
end
end
