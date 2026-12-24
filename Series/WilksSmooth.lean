module

public import Series.Wilks

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory Filter Set

open scoped Topology

/- Uniform directional curvature bounds imply the local quadratic expansion.
   All derivatives below are taken in the local, information-scaled chart. -/
variable {m q : ℕ}

def energy (u : LocalCoord m q) := sumSquares u.1 + sumSquares u.2

def scoreProduct (s u : LocalCoord m q) :=
  (∑ i, s.1 i * u.1 i) + ∑ i, s.2 i * u.2 i

theorem quadratic_form (s u : LocalCoord m q) :
    quadLog s u = scoreProduct s u - energy u / 2 := by
  simp only [quadLog, localQuad, energy, scoreProduct, sumSquares,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

theorem second_order_bound {f d h : ℝ → ℝ} {v ε : ℝ}
    (df : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (d x) x)
    (dd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt d (h x) x)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, |h x + v| ≤ ε) :
    |f 1 - f 0 - (d 0 - v/2)| ≤ ε := by
  let F := fun x => f x - f 0 - (d 0*x - v/2*x^2)
  let D := fun x => d x - (d 0 - v*x)
  have hd (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt F (D x) x := by
    convert ((df x hx).sub_const (f 0)).sub (((hasDerivAt_id' x).const_mul (d 0)).sub
      (((hasDerivAt_id' x).pow 2).const_mul (v/2))) using 1
    simp [D]; ring
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hh (t) (ht : t ∈ Icc 0 x) : HasDerivAt D (h t + v) t := by
    convert (dd t ⟨ht.1,ht.2.trans hx.2.le⟩).sub
      (((hasDerivAt_id' t).const_mul v).const_sub (d 0)) using 1
    ring
  obtain ⟨t,ht,eg⟩ := exists_hasDerivAt_eq_slope D (fun t => h t + v) hx.1
    (fun u hu => (hh u hu).continuousAt.continuousWithinAt)
    (fun u hu => hh u (Ioo_subset_Icc_self hu))
  have hx' := hc t ⟨ht.1.le,ht.2.le.trans hx.2.le⟩
  have dz : D 0 = 0 := by simp [D]
  rw [dz,sub_zero,sub_zero,eq_div_iff hx.1.ne'] at eg
  simp only [F, mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0), sub_self,sub_zero,
    mul_one,one_pow,div_one] at e
  rw [← e, ← eg, abs_mul, abs_of_pos hx.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx.2.le).trans hx'

def CurvatureOn (L : LocalCoord m q → ℝ) (s : LocalCoord m q) (R ε : ℝ) :=
  ∀ u : LocalCoord m q, ‖u‖ ≤ R →
    ∃ d h : ℝ → ℝ, d 0 = scoreProduct s u ∧
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun t : ℝ => L (t • u)) (d x) x) ∧
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivAt d (h x) x) ∧
      (∀ x ∈ Icc (0:ℝ) 1, |h x + energy u| ≤ ε)

theorem curvature_to_quadratic {L : LocalCoord m q → ℝ} {s : LocalCoord m q} {R ε : ℝ}
    (h : CurvatureOn L s R ε) : QuadraticOn L id s (L 0) R ε := by
  intro u hu
  obtain ⟨d,g,e,hd,hg,hc⟩ := h u hu
  simpa only [one_smul,zero_smul,e,quadratic_form,id_eq] using second_order_bound hd hg hc

theorem coord_energy_bound {d : ℕ} (x : Fin d → ℝ) : ‖x‖^2 ≤ sumSquares x := by
  have hn : 0 ≤ sumSquares x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖x‖ ≤ √(sumSquares x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hn]
    exact Finset.single_le_sum (f := fun i => x i^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt hn, norm_nonneg x]

theorem quadratic_coercive (s u : LocalCoord m q) :
    quadLog s u ≤ energy s - ‖u‖^2 / 4 := by
  have aux {d : ℕ} (a b : Fin d → ℝ) :
      localQuad a b ≤ sumSquares a - sumSquares b / 4 := by
    unfold localQuad sumSquares
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i/2)]
  unfold quadLog energy
  rw [Prod.norm_def]
  have p := coord_energy_bound u.1
  have r := coord_energy_bound u.2
  rcases le_total ‖u.1‖ ‖u.2‖ with he|he
  · rw [max_eq_right he]; nlinarith [aux s.1 u.1,aux s.2 u.2,sq_nonneg ‖u.1‖]
  · rw [max_eq_left he]; nlinarith [aux s.1 u.1,aux s.2 u.2,sq_nonneg ‖u.2‖]

def coordinateNull (m q : ℕ) : Set (LocalCoord m q) := {u | u.2 = 0}

theorem concave_peaks {L : LocalCoord m q → ℝ} {s : LocalCoord m q} {K R : ℝ}
    (hc : Continuous L) (hl : ConcaveOn ℝ univ L) (hs : energy s < K) (hr : 0 < R)
    (hk : K+1 < R^2/4) (he : QuadraticOn L id s (L 0) R 1) :
    PeaksInside L id (coordinateNull m q) R := by
  have outside (u : LocalCoord m q) (hu : R < ‖u‖) : L u < L 0 := by
    by_contra! h
    let a := R/‖u‖
    have hp := hr.trans hu
    have ha : 0 < a := div_pos hr hp
    have ha' : a < 1 := (div_lt_one hp).mpr hu
    have hm := hl.2 (mem_univ u) (mem_univ 0) ha.le (sub_nonneg.mpr ha'.le)
      (show a+(1-a)=1 by ring)
    simp only [smul_zero, add_zero,smul_eq_mul] at hm
    have hu' : ‖a • u‖ = R := by rw [norm_smul_of_nonneg ha.le,div_mul_cancel₀ _ hp.ne']
    have hq := quadratic_coercive s (a • u)
    rw [hu'] at hq
    have hb := (abs_le.mp (he (a • u) hu'.le)).2
    simp only [id_eq] at hb
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  let B := Metric.closedBall (0 : LocalCoord m q) R
  have hB : IsCompact B := isCompact_closedBall _ _
  have h0 : (0 : LocalCoord m q) ∈ B := Metric.mem_closedBall_self hr.le
  have hC : IsClosed (coordinateNull m q) := isClosed_eq continuous_snd continuous_const
  have h0' : (0 : LocalCoord m q) ∈ coordinateNull m q := rfl
  obtain ⟨x,hx,mx⟩ := hB.exists_isMaxOn ⟨0,h0⟩ hc.continuousOn
  obtain ⟨y,hy,my⟩ := (hB.inter_right hC).exists_isMaxOn ⟨0,h0,h0'⟩ hc.continuousOn
  have ball (u : LocalCoord m q) : u ∈ B ↔ ‖u‖ ≤ R := by
    unfold B; rw [Metric.mem_closedBall,dist_zero_right]
  refine ⟨x,y,⟨hy.2,?_,?_⟩,(ball _).mp hx,(ball _).mp hy.1⟩
  · intro u
    by_cases h : u ∈ B
    · exact mx h
    · exact (outside u (lt_of_not_ge (mt (ball u).mpr h))).le.trans (mx h0)
  · intro u hu
    by_cases h : u ∈ B
    · exact my ⟨h,hu⟩
    · exact (outside u (lt_of_not_ge (mt (ball u).mpr h))).le.trans (my ⟨h0,h0'⟩)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {L : ℕ → Ω → LocalCoord m q → ℝ} {S : ℕ → Ω → LocalCoord m q}
  {Z : Ω' → LocalCoord m q}

def InformationLimit (P : Measure Ω) (L : ℕ → Ω → LocalCoord m q → ℝ)
    (S : ℕ → Ω → LocalCoord m q) :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P.real {ω | ¬CurvatureOn (L n ω) (S n ω) R ε}) atTop (𝓝 0)

theorem lan_from_information (h : InformationLimit P L S) :
    UniformLAN P L (fun _ => id) S (fun n ω => L n ω 0) := by
  intro R hr ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h R hr ε he)
    (fun _ => measureReal_nonneg) (fun n => ?_)
  exact measureReal_mono (fun ω hn hq => hn (curvature_to_quadratic hq))

theorem localization_from_concavity
    (hc : ∀ n ω, Continuous (L n ω)) (hl : ∀ n ω, ConcaveOn ℝ univ (L n ω))
    (lan : UniformLAN P L (fun _ => id) S (fun n ω => L n ω 0))
    (clt : TendstoInDistribution S atTop Z (fun _ => P) Q) :
    LocalizedMaxima P L (fun _ => id) (coordinateNull m q) := by
  intro δ hd
  have d : 0 < δ/2 := by positivity
  have hg : Continuous (energy (m := m) (q := q)) := by unfold energy sumSquares; fun_prop
  obtain ⟨K,hK,ht⟩ := score_tail (clt.continuous_comp (g := energy) hg) d
  let R := 4*(K+1)
  have hr : 0 < R := by unfold R; positivity
  have hk : K+1 < R^2/4 := by unfold R; nlinarith
  refine ⟨R,hr,?_⟩
  filter_upwards [ht,(lan R hr 1 zero_lt_one).eventually (gt_mem_nhds d)] with n h₁ h₂
  let U := {ω | K ≤ ‖energy (S n ω)‖}
  let V := {ω | ¬ QuadraticOn (L n ω) id (S n ω) (L n ω 0) R 1}
  have u : P.real U < δ/2 := h₁
  have v : P.real V < δ/2 := h₂
  refine lt_of_le_of_lt (measureReal_mono (s₂ := U ∪ V) ?_) ?_
  · intro ω ho
    by_cases hu : ω ∈ U
    · exact Or.inl hu
    · have he : energy (S n ω) < K :=
        (le_abs_self _).trans_lt (lt_of_not_ge hu)
      exact Or.inr (fun h => ho (concave_peaks (hc n ω) (hl n ω) he hr hk h))
  · linarith [measureReal_union_le (μ := P) U V]

/-- Regular concave log likelihoods in centered local coordinates. Uniform
    convergence of directional information and a score CLT suffice. No optimizer,
    asymptotic quadratic expansion or likelihood-ratio limit is a hypothesis. -/
theorem wilks_of_curvature (hq : 0 < q)
    (hc : ∀ n ω, Continuous (L n ω)) (hl : ∀ n ω, ConcaveOn ℝ univ (L n ω))
    (info : InformationLimit P L S)
    (clt : TendstoInDistribution S atTop Z (fun _ => P) Q)
    (hz : ∀ i, HasLaw (fun ω => (Z ω).2 i) (gaussianReal 0 1) Q)
    (hi : iIndepFun (fun i ω => (Z ω).2 i) Q)
    (hm : ∀ n, AEMeasurable (lrSeq L (coordinateNull m q) n) P) :
    TendstoInDistribution (lrSeq L (coordinateNull m q)) atTop
      (fun ω => sumSquares (Z ω).2) (fun _ => P) Q ∧
    HasLaw (fun ω => sumSquares (Z ω).2) (chi q) Q := by
  have lan := lan_from_information info
  have loc := localization_from_concavity hc hl lan clt
  exact wilks_lan hq (fun _ _ => .of_forall fun _ =>
    ⟨fun _ h => h, fun u _ => ⟨u,rfl,fun h => h⟩⟩) lan loc clt hz hi hm

end Series
end
end
