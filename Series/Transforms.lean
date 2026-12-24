module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

open ProbabilityTheory MeasureTheory Filter
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/- SciCompR 8.1. Express uniformity by the CDF on [0,1]. -/
omit [IsProbabilityMeasure μ] in
theorem cdf_inside (hs : StrictMono (cdf μ)) (x : ℝ) : cdf μ x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨lt_of_le_of_lt (cdf_nonneg μ (x-1)) (hs (by linarith)),
   lt_of_lt_of_le (hs (show x < x+1 by linarith)) (cdf_le_one μ _)⟩

omit [IsProbabilityMeasure μ] in
theorem cdf_onto (hc : Continuous (cdf μ)) (hs : StrictMono (cdf μ))
    {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    cdf μ (Function.invFun (cdf μ) u) = u := by
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu.2)).exists
  have e : cdf μ a < u := ha
  have e' : u < cdf μ b := hb
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (hs.lt_iff_lt.mp (e.trans e')).le
    hc.continuousOn (show u ∈ Set.Icc (cdf μ a) (cdf μ b) from ⟨e.le,e'.le⟩)
  exact Function.invFun_eq ⟨x, hx⟩

theorem probability_integral_transform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hy : HasLaw Y μ P)
    (hc : Continuous (cdf μ)) (hs : StrictMono (cdf μ)) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    P.real {ω | cdf μ (Y ω) ≤ u} = u := by
  rcases hu.1.eq_or_lt with he | h0
  · subst u
    have e : {ω | cdf μ (Y ω) ≤ 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω => not_le_of_gt (cdf_inside hs (Y ω)).1
    simp [e]
  rcases hu.2.eq_or_lt with he | h1
  · subst u
    simp [cdf_le_one]
  let x := Function.invFun (cdf μ) u
  have hx : cdf μ x = u := cdf_onto hc hs ⟨h0,h1⟩
  have e : {ω | cdf μ (Y ω) ≤ u} = {ω | Y ω ≤ x} := by
    ext ω; change cdf μ (Y ω) ≤ u ↔ Y ω ≤ x
    exact hx ▸ hs.le_iff_le
  rw [e, hy.measureReal_eq (p := fun y => y ≤ x) measurableSet_Iic]
  exact (cdf_eq_real μ x).symm.trans hx

omit [IsProbabilityMeasure μ] in
theorem inverse_transform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hu : ∀ u ∈ Set.Icc (0:ℝ) 1, P.real {ω | U ω ≤ u} = u)
    (hp : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0:ℝ) 1)
    (hc : Continuous (cdf μ)) (hs : StrictMono (cdf μ)) (x : ℝ) :
    P.real {ω | Function.invFun (cdf μ) (U ω) ≤ x} = cdf μ x := by
  refine Eq.trans (b := P.real {ω | U ω ≤ cdf μ x}) ?_
    (hu _ ⟨cdf_nonneg μ x, cdf_le_one μ x⟩)
  apply measureReal_congr
  filter_upwards [hp] with ω hω
  rw [← hs.le_iff_le, cdf_onto hc hs hω]

/-- SciCompR 8.2, independent proposal and uniform draw in iterated-integral form. -/
def acceptMass (g r : ℝ → ℝ) (S : Set ℝ) :=
  ∫ x in S, g x * ∫ u in Set.Icc (0:ℝ) 1, (Set.Iic (r x)).indicator (1 : ℝ → ℝ) u

theorem uniform_accept {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    (∫ t in Set.Icc (0:ℝ) 1, (Set.Iic u).indicator (1 : ℝ → ℝ) t) = u := by
  rw [setIntegral_indicator measurableSet_Iic]
  have e : Set.Icc (0:ℝ) 1 ∩ Set.Iic u = Set.Icc 0 u := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun w => ⟨w.1.1,w.2⟩, fun w => ⟨⟨w.1,w.2.trans h.2⟩, w.2⟩⟩
  rw [e]
  simp [Real.volume_real_Icc_of_le h.1]

theorem rejection_sampling {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (henv : ∀ x, f x ≤ c*g x)
    (hn : (∫ x, f x) = 1) (t : ℝ) :
    let r := fun x => f x/(c*g x)
    acceptMass g r Set.univ = 1/c ∧
    acceptMass g r (Set.Iic t) / acceptMass g r Set.univ = ∫ x in Set.Iic t, f x := by
  intro r
  have e (x : ℝ) :
      g x * (∫ u in Set.Icc (0:ℝ) 1, (Set.Iic (r x)).indicator (1 : ℝ → ℝ) u) =
      f x / c := by
    rcases (hg x).eq_or_lt with hz | hp
    · have h : f x = 0 := le_antisymm (by simpa [← hz] using henv x) (hf x)
      rw [← hz, h]; simp
    have hr : r x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (hf x) (by positivity), (div_le_one (by positivity)).mpr (henv x)⟩
    rw [uniform_accept hr]
    unfold r; field_simp
  unfold acceptMass
  simp_rw [e]
  rw [setIntegral_univ, integral_div, hn, integral_div]
  exact ⟨rfl, by field_simp⟩

end Series
end
end
