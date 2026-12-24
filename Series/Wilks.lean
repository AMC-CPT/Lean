module

public import Series.NormalSample

@[expose] public section
noncomputable section
namespace Series

open MeasureTheory ProbabilityTheory Real Filter Set

open scoped Topology

/- CTDA 9.1, PMx 9.1. In local information-orthonormal coordinates the
   first m directions are nuisance directions and the last q are tested. -/
abbrev LocalCoord (m q : ℕ) := (Fin m → ℝ) × (Fin q → ℝ)

variable {m q : ℕ} {Θ Ω Ω' : Type*}

def sumSquares {d : ℕ} (v : Fin d → ℝ) := ∑ i, (v i)^2

def localQuad {d : ℕ} (s u : Fin d → ℝ) := ∑ i, (s i * u i - (u i)^2/2)

def quadLog (s u : LocalCoord m q) :=
  localQuad s.1 u.1 + localQuad s.2 u.2

theorem complete_score_square {d : ℕ} (s u : Fin d → ℝ) :
    localQuad s u = (sumSquares s - sumSquares (u-s))/2 := by
  unfold localQuad sumSquares
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem score_maximum {d : ℕ} (s u : Fin d → ℝ) :
    localQuad s u ≤ sumSquares s / 2 ∧ localQuad s s = sumSquares s / 2 := by
  rw [complete_score_square, complete_score_square, sub_self]
  have h : 0 ≤ sumSquares (u-s) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith, by simp [sumSquares]⟩

/-- Supremum likelihood ratio in log-likelihood parametrization. -/
def lrStatistic (L : Θ → ℝ) (H : Set Θ) :=
  -2 * log (sSup ((fun θ => exp (L θ)) '' H) / sSup (Set.range (fun θ => exp (L θ))))

def PeakPair (L : Θ → ℝ) (H : Set Θ) (a b : Θ) : Prop :=
  b ∈ H ∧ (∀ θ, L θ ≤ L a) ∧ ∀ θ ∈ H, L θ ≤ L b

theorem lr_at_peaks {L : Θ → ℝ} {H : Set Θ} {a b : Θ} (h : PeakPair L H a b) :
    lrStatistic L H = 2*(L a - L b) := by
  have hf : IsGreatest (Set.range (fun θ => exp (L θ))) (exp (L a)) := by
    refine ⟨⟨a,rfl⟩,?_⟩
    rintro _ ⟨θ,rfl⟩
    exact exp_le_exp.mpr (h.2.1 θ)
  have hr : IsGreatest ((fun θ => exp (L θ)) '' H) (exp (L b)) := by
    refine ⟨⟨b,h.1,rfl⟩,?_⟩
    rintro _ ⟨θ,hθ,rfl⟩
    exact exp_le_exp.mpr (h.2.2 θ hθ)
  rw [lrStatistic, hf.csSup_eq, hr.csSup_eq, ← exp_sub, log_exp]
  ring

/-- The chart need only cover bounded sets eventually. The null is flat
    in the chart. No distributional conclusion about either optimizer is assumed. -/
def CoversNull (φ : Θ → LocalCoord m q) (H : Set Θ) (R : ℝ) :=
  (∀ θ ∈ H, (φ θ).2 = 0) ∧
  ∀ u, ‖u‖ ≤ R → ∃ θ, φ θ = u ∧ (u.2 = 0 → θ ∈ H)

def PeaksInside (L : Θ → ℝ) (φ : Θ → LocalCoord m q) (H : Set Θ) (R : ℝ) :=
  ∃ a b, PeakPair L H a b ∧ ‖φ a‖ ≤ R ∧ ‖φ b‖ ≤ R

def QuadraticOn (L : Θ → ℝ) (φ : Θ → LocalCoord m q) (s : LocalCoord m q)
    (base R ε : ℝ) : Prop :=
  ∀ θ, ‖φ θ‖ ≤ R → |L θ - base - quadLog s (φ θ)| ≤ ε

/-- Four comparisons give the likelihood-ratio error bound. -/
theorem wilks_sandwich {L : Θ → ℝ} {H : Set Θ} {s : LocalCoord m q}
    {φ : Θ → LocalCoord m q} {base R ε : ℝ}
    (hc : CoversNull φ H R) (hs : ‖s‖ ≤ R)
    (hp : PeaksInside L φ H R) (he : QuadraticOn L φ s base R ε) :
    |lrStatistic L H - sumSquares s.2| ≤ 4*ε := by
  obtain ⟨a,b,hab,ha,hb⟩ := hp
  obtain ⟨i,hi,_⟩ := hc.2 s hs
  have h0 : ‖(s.1,(0 : Fin q → ℝ))‖ ≤ R := by
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (norm_fst_le s).trans hs
  obtain ⟨j,hj,hjH⟩ := hc.2 (s.1,0) h0
  have ei := (abs_le.mp (he i (hi ▸ hs))).1
  have ej := (abs_le.mp (he j (hj ▸ h0))).1
  have ea := (abs_le.mp (he a ha)).2
  have eb := (abs_le.mp (he b hb)).2
  have hz : localQuad s.2 0 = 0 := by simp [localQuad]
  rw [hi,quadLog,(score_maximum s.1 s.1).2,(score_maximum s.2 s.2).2] at ei
  rw [hj,quadLog,hz] at ej
  rw [quadLog,hc.1 b hab.1,hz] at eb
  rw [quadLog] at ea
  have u := (score_maximum s.1 (φ a).1).1
  have v := (score_maximum s.2 (φ a).2).1
  have w := (score_maximum s.1 (φ b).1).1
  have w' := (score_maximum s.1 s.1).2
  rw [lr_at_peaks hab,abs_le]
  constructor <;> linarith [hab.2.1 i,hab.2.2 j (hjH rfl)]

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A weakly convergent score is bounded in probability. -/
theorem score_tail {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, P.real {ω | R ≤ ‖X n ω‖} < δ := by
  let C (r : ℕ) := {x : E | (r:ℝ) ≤ ‖x‖}
  have hc (r) : IsClosed (C r) := isClosed_le continuous_const continuous_norm
  have h0 : (⋂ r, C r) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨r,hr⟩ := exists_nat_gt ‖x‖
    exact hr.not_ge (Set.mem_iInter.mp hx r)
  have ht := tendsto_measure_iInter_atTop (μ := Q.map Z)
    (fun r => (hc r).measurableSet.nullMeasurableSet)
    (show Antitone C from fun i j hij x hx =>
      le_trans (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij) (show (j:ℝ) ≤ ‖x‖ from hx))
    ⟨0, by finiteness⟩
  rw [h0,measure_empty] at ht
  obtain ⟨r,hr,hr'⟩ := ((ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hd))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨r,by exact_mod_cast hr',?_⟩
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hc r)
  filter_upwards [eventually_lt_of_limsup_lt (he.trans_lt hr)] with n hn
  change (P.map (X n)) (C r) < ENNReal.ofReal δ at hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hc r).measurableSet] at hn
  exact (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr hn |>.trans_eq
    (ENNReal.toReal_ofReal hd.le)

/-- Uniform LAN in the local coordinate chart, on each fixed bounded set.
    The exponentiated log likelihood may be rescaled by a common random factor. -/
def UniformLAN (P : Measure Ω) (L : ℕ → Ω → Θ → ℝ) (φ : ℕ → Θ → LocalCoord m q)
    (S : ℕ → Ω → LocalCoord m q) (base : ℕ → Ω → ℝ) :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P.real {ω | ¬QuadraticOn (L n ω) (φ n) (S n ω) (base n ω) R ε})
      atTop (𝓝 0)

/-- Both maxima are attained inside a bounded local set with arbitrarily high
    probability, eventually. This does not require measurable optimizer selections. -/
def LocalizedMaxima (P : Measure Ω) (L : ℕ → Ω → Θ → ℝ)
    (φ : ℕ → Θ → LocalCoord m q) (H : Set Θ) :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
    ∀ᶠ n in atTop, P.real {ω | ¬PeaksInside (L n ω) (φ n) H R} < δ

def lrSeq (L : ℕ → Ω → Θ → ℝ) (H : Set Θ) (n : ℕ) (ω : Ω) := lrStatistic (L n ω) H

variable {L : ℕ → Ω → Θ → ℝ} {H : Set Θ} {φ : ℕ → Θ → LocalCoord m q}
  {S : ℕ → Ω → LocalCoord m q} {base : ℕ → Ω → ℝ} {Z : Ω' → LocalCoord m q}

theorem wilks_approximation
    (chart : ∀ R, 0 < R → ∀ᶠ n in atTop, CoversNull (φ n) H R)
    (lan : UniformLAN P L φ S base) (peaks : LocalizedMaxima P L φ H)
    (clt : TendstoInDistribution S atTop Z (fun _ => P) Q) :
    TendstoInMeasure P (lrSeq L H - fun n ω => sumSquares (S n ω).2) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le measureReal_nonneg, ?_⟩
  intro δ hd
  have d : 0 < δ/3 := by positivity
  obtain ⟨r,hr,ht⟩ := score_tail clt d
  obtain ⟨b,_,hp⟩ := peaks _ d
  let R := max r b
  have hR : 0 < R := hr.trans_le (le_max_left r b)
  filter_upwards [ht,hp,chart R hR,(lan R hR (ε/8) (by positivity)).eventually
    (gt_mem_nhds d)] with n ht' hp' hc hl
  let U := {ω | r ≤ ‖S n ω‖}
  let V := {ω | ¬PeaksInside (L n ω) (φ n) H b}
  let W := {ω | ¬QuadraticOn (L n ω) (φ n) (S n ω) (base n ω) R (ε/8)}
  refine lt_of_le_of_lt (measureReal_mono (s₂ := (U ∪ V) ∪ W) ?_) ?_
  · intro ω hω
    by_contra ho
    have hu : ω ∉ U := fun h => ho (Or.inl (Or.inl h))
    have hv : ω ∉ V := fun h => ho (Or.inl (Or.inr h))
    have hw : ω ∉ W := fun h => ho (Or.inr h)
    have hs : ‖S n ω‖ ≤ R :=
      (lt_of_not_ge (show ¬ r ≤ ‖S n ω‖ from hu)).le.trans (le_max_left _ _)
    obtain ⟨x,y,hxy,hx,hy⟩ := (not_not.mp hv : PeaksInside (L n ω) (φ n) H b)
    have hb : PeaksInside (L n ω) (φ n) H R :=
      ⟨x,y,hxy,hx.trans (le_max_right _ _),hy.trans (le_max_right _ _)⟩
    have he' := wilks_sandwich hc hs hb
      (show QuadraticOn (L n ω) (φ n) (S n ω) (base n ω) R (ε/8) from not_not.mp hw)
    change ε ≤ ‖lrStatistic (L n ω) H - sumSquares (S n ω).2 - (0:ℝ)‖ at hω
    rw [sub_zero,Real.norm_eq_abs] at hω
    linarith
  · have hu : P.real U < δ/3 := ht'
    have hv : P.real V < δ/3 := hp'
    have hw : P.real W < δ/3 := hl
    linarith [measureReal_union_le (μ := P) U V, measureReal_union_le (μ := P) (U ∪ V) W]

omit [IsProbabilityMeasure Q] in
theorem independent_normal_squares (hq : 0 < q)
    (hz : ∀ i, HasLaw (fun ω => (Z ω).2 i) (gaussianReal 0 1) Q)
    (hi : iIndepFun (fun i ω => (Z ω).2 i) Q) :
    HasLaw (fun ω => sumSquares (Z ω).2) (chi q) Q := by
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let Y := fun i ω => ((Z ω).2 i)^2
  have hy (i) : HasLaw (Y i) (chi 1) Q := standard_square_law.comp (hz i)
  have hyi : iIndepFun Y Q := hi.comp (fun _ x => x^2) (by intro i; fun_prop)
  have h := chi_square_sum_law (fun _ : Fin q => 1) (fun _ => zero_lt_one) hy hyi
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  apply h.congr
  exact ae_of_all _ fun ω => by simp [sumSquares,Finset.sum_apply,Y]

/-- General finite-dimensional Wilks theorem in regular local coordinates.
    The dimension is m+q, the null dimension is m, and q may be any positive
    integer. The only limiting normal law required is for the efficient score. -/
theorem wilks_lan (hq : 0 < q)
    (chart : ∀ R, 0 < R → ∀ᶠ n in atTop, CoversNull (φ n) H R)
    (lan : UniformLAN P L φ S base) (peaks : LocalizedMaxima P L φ H)
    (clt : TendstoInDistribution S atTop Z (fun _ => P) Q)
    (hz : ∀ i, HasLaw (fun ω => (Z ω).2 i) (gaussianReal 0 1) Q)
    (hi : iIndepFun (fun i ω => (Z ω).2 i) Q)
    (hm : ∀ n, AEMeasurable (lrSeq L H n) P) :
    TendstoInDistribution (lrSeq L H) atTop (fun ω => sumSquares (Z ω).2) (fun _ => P) Q ∧
    HasLaw (fun ω => sumSquares (Z ω).2) (chi q) Q := by
  have hc : Continuous (fun s : LocalCoord m q => sumSquares s.2) := by
    unfold sumSquares; fun_prop
  exact ⟨tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (clt.continuous_comp (g := fun s : LocalCoord m q => sumSquares s.2) hc) (wilks_approximation chart lan peaks clt) hm,
    independent_normal_squares hq hz hi⟩

end Series
end
end
