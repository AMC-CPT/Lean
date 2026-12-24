module

public import Series.WilksTest

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory Filter Set

open scoped Topology

/- A worked model for CTDA 9.1 and PMx 9.1. In the unit-covariance
   Gaussian location likelihood, write the displacement as u / √n.
   Parameter-independent constants are dropped. -/
variable {m q : ℕ} {Ω : Type*}

def locationBlock {d : ℕ} (n : ℕ) (x : ℕ → Fin d → ℝ) (u : Fin d → ℝ) :=
  ∑ j, ∑ i ∈ Finset.range n, -((x i j-u j/√(n:ℝ))^2)/2

theorem location_expansion {d n : ℕ} (hn : 0 < n) (x : ℕ → Fin d → ℝ) (u : Fin d → ℝ) :
    locationBlock n x u - locationBlock n x 0 =
      localQuad (fun j => (√(n:ℝ))⁻¹ * ∑ i ∈ Finset.range n, x i j) u := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [locationBlock,locationBlock,localQuad,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_sub_distrib]
  have e (i : ℕ) : -((x i j-u j/√(n:ℝ))^2)/2 - -((x i j-(0 : Fin d → ℝ) j/√(n:ℝ))^2)/2 =
      x i j*(u j/√(n:ℝ)) - (u j/√(n:ℝ))^2/2 := by simp only [Pi.zero_apply]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,div_pow,Real.sq_sqrt h.le]
  field_simp

def locationLog (X : ℕ → Ω → ScoreSpace m q) (n : ℕ) (ω : Ω) (u : LocalCoord m q) :=
  locationBlock n (fun i j => X i ω (.inl j)) u.1 +
    locationBlock n (fun i j => X i ω (.inr j)) u.2

theorem quadratic_lr {L : LocalCoord m q → ℝ} (s : LocalCoord m q)
    (hexp : ∀ u, L u - L 0 = quadLog s u) :
    lrStatistic L (coordinateNull m q) = sumSquares s.2 := by
  have hm (u) := (score_maximum s.1 u).1
  have hn (u) := (score_maximum s.2 u).1
  have h₁ := (score_maximum s.1 0).2
  have h₂ := (score_maximum s.2 0).2
  have h₀ : localQuad s.2 0 = 0 := by simp [localQuad]
  simp only [quadLog] at hexp
  let b : LocalCoord m q := (s.1,0)
  have eb : L b - L 0 = localQuad s.1 s.1 + localQuad s.2 0 := hexp b
  have h : PeakPair L (coordinateNull m q) s b := by
    refine ⟨rfl,fun u => ?_,fun u hu => ?_⟩
    · linarith [hm u.1,hn u.2,hexp u,hexp s]
    · have e := hexp u
      rw [show u.2 = 0 from hu] at e
      linarith [hm u.1]
  rw [lr_at_peaks h]
  linarith [hexp s]

theorem location_lr (X : ℕ → Ω → ScoreSpace m q) (n : ℕ) (ω : Ω) :
    lrSeq (locationLog X) (coordinateNull m q) n ω =
      sumSquares (normalizedScore X n ω).2 := by
  by_cases hn : n = 0
  · subst n
    have h : PeakPair (locationLog X 0 ω) (coordinateNull m q) 0 0 :=
      ⟨rfl,fun _ => by simp [locationLog,locationBlock],fun _ _ => by simp [locationLog,locationBlock]⟩
    rw [lrSeq,lr_at_peaks h]
    simp [sumSquares,normalizedScore,splitScore]
  apply quadratic_lr
  intro u
  unfold locationLog
  simp only [Prod.fst_zero,Prod.snd_zero]
  rw [add_sub_add_comm, location_expansion (Nat.pos_of_ne_zero hn),
    location_expansion (Nat.pos_of_ne_zero hn)]
  simp [quadLog,normalizedScore,splitScore]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ScoreSpace m q}

/-- A full limit proof for the quadratic location model. The sampling
    assumptions below also allow non-Gaussian standardized observations. -/
theorem location_wilks (hq : 0 < q)
    (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hcov : ∀ i j, cov[fun ω => X 0 ω i, fun ω => X 0 ω j; P] = (1 : Matrix _ _ ℝ) i j)
    (hind : iIndepFun X P) (heq : ∀ k, IdentDistrib (X k) (X 0) P P) :
    TendstoInDistribution (lrSeq (locationLog X) (coordinateNull m q)) atTop
      (fun w => sumSquares (scoreLimit m q w).2) (fun _ => P) (scoreGaussian m q) ∧
    HasLaw (fun w => sumSquares (scoreLimit m q w).2) (chi q) (scoreGaussian m q) := by
  have he : lrSeq (locationLog X) (coordinateNull m q) =
      fun n ω => sumSquares (normalizedScore X n ω).2 := funext fun n => funext (location_lr X n)
  rw [he]
  exact ⟨(score_clt hmean hcov hind heq).continuous_comp
    (g := fun u : LocalCoord m q => sumSquares u.2) (by unfold sumSquares; fun_prop),
    independent_normal_squares hq (Z := scoreLimit m q) (tested_coordinate_law m)
      (tested_coordinate_independence m q)⟩

end Series
end
end
