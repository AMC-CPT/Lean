module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open ProbabilityTheory MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
/-- CTDA 6.1. Compute the second moment by shifting the binomial weight by one. -/
theorem binomial_second (n : ℕ) (p : unitInterval) :
    (∫ x : ℝ, x^2 ∂(Measure.map Nat.cast (binomial n p))) =
      n * (p:ℝ) * (1 - p) + (n * (p:ℝ))^2 := by
  cases n with
  | zero => simp
  | succ n =>
    let Q : Measure ℝ := Measure.map Nat.cast (binomial n p)
    have h : HasLaw id Q Q := ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have he : (∫ x : ℝ, (x+1) ∂Q) = (p:ℝ) * n + 1 := by
      have hx : Integrable id Q := integrable_map_cast_binomial id
      change (∫ x : ℝ, (id x + 1) ∂Q) = _
      rw [integral_add (f := id) hx (integrable_const (1:ℝ)), integral_of_hasLaw_binomial h]
      simp [Q]
    calc
      _ = ((n:ℝ)+1) * (p:ℝ) * (∫ x : ℝ, (x+1) ∂Q) := by
        unfold Q
        rw [integral_map_cast_binomial, integral_map_cast_binomial,
          ← Nat.range_succ_eq_Iic, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), smul_zero, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have e : (((n+1).choose (k+1)):ℝ)*((k:ℝ)+1) =
            ((n:ℝ)+1)*(n.choose k:ℝ) := by exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
        simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, pow_succ]
        linear_combination (p:ℝ) ^ k * p.val * (1 - p.val) ^ (n - k) * ((k:ℝ)+1) * e
      _ = _ := by rw [he]; push_cast; ring

theorem binomial_moments {n : ℕ} {p : unitInterval} {Y : Ω → ℝ}
    (h : HasLaw Y (Measure.map Nat.cast (binomial n p)) P) :
    (∫ ω, Y ω ∂P) = n * (p:ℝ) ∧ variance Y P = n * (p:ℝ) * (1 - p) := by
  let Q : Measure ℝ := Measure.map Nat.cast (binomial n p)
  have hid : HasLaw id Q Q := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hm : MemLp id 2 Q := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_map_cast_binomial _)
  refine ⟨(integral_of_hasLaw_binomial h).trans (mul_comm _ _), ?_⟩
  rw [h.variance_eq]
  change variance id Q = _
  rw [variance_eq_sub hm, integral_of_hasLaw_binomial hid]
  change (∫ x : ℝ, x^2 ∂(Measure.map Nat.cast (binomial n p))) - _ = _
  rw [binomial_second]; ring

/-- SciCompR 7.1. The variance argument s represents σ². -/
theorem gaussian_interval_mgf {μ : ℝ} {s : NNReal} {Y : Ω → ℝ}
    (h : HasLaw Y (gaussianReal μ s) P) (hs : s ≠ 0) (a b t : ℝ) :
    P (Y ⁻¹' Set.Icc a b) = ENNReal.ofReal (∫ x in Set.Icc a b, gaussianPDFReal μ s x) ∧
    mgf Y P t = Real.exp (μ*t + s*t^2/2) := by
  refine ⟨?_, mgf_gaussianReal h t⟩
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Icc, h.map_eq,
    gaussianReal_apply_eq_integral μ hs]

/-- SciCompR 7.6. Rewrite the centered-sum CLT on the scale of the sample mean. -/
theorem standardized_clt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {Z : Ω' → ℝ} (hz : HasLaw Z (gaussianReal 0 1) Q)
    (hx : MemLp (X 0) 2 P) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    {σ : ℝ} (hs : 0 < σ) (hv : variance (X 0) P = σ^2) :
    TendstoInDistribution
      (fun (n : ℕ) ω => ((∑ i ∈ Finset.range n, X i ω) / n - (∫ x, X 0 x ∂P)) /
        (σ / Real.sqrt n)) atTop Z (fun _ => P) Q := by
  let Y := fun i ω => σ⁻¹ * X i ω
  have hy : variance (Y 0) P = 1 := by
    unfold Y; rw [variance_const_mul, hv]; field_simp
  have hz' : HasLaw Z (gaussianReal 0 (variance (Y 0) P).toNNReal) Q := by
    simpa only [hy, Real.toNNReal_one] using hz
  have fi : iIndepFun Y P := hi.comp (fun _ x => σ⁻¹ * x) (fun _ => by fun_prop)
  have fd (i) : IdentDistrib (Y i) (Y 0) P P :=
    (hd i).comp (u := fun x => σ⁻¹ * x) (by fun_prop)
  have ht := tendstoInDistribution_inv_sqrt_mul_sum_sub hz' (hx.const_mul _) fi fd
  refine ht.congr (fun n => Filter.Eventually.of_forall fun ω => ?_) (Filter.EventuallyEq.rfl)
  dsimp only [Y]
  rw [integral_const_mul, ← Finset.mul_sum]
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0:ℝ) < n := by positivity
  have hq : 0 < Real.sqrt n := by positivity
  field_simp
  ring_nf
  simp [Real.sq_sqrt hp.le]
  ring

end Series
end
end
