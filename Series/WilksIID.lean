module

public import Series.WilksSmooth

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory Filter Set

open scoped Topology

variable {m q : ℕ}

/-- Coordinates after whitening and alignment with the tangent space of the null. -/
abbrev ScoreSpace (m q : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin q)

def splitScore (v : ScoreSpace m q) : LocalCoord m q :=
  (fun i => v (.inl i), fun i => v (.inr i))

def scoreGaussian (m q : ℕ) :=
  Measure.pi (fun _ : Fin m ⊕ Fin q => gaussianReal 0 1)

instance (m q : ℕ) : IsProbabilityMeasure (scoreGaussian m q) := by
  unfold scoreGaussian
  infer_instance

def scoreLimit (m q : ℕ) (w : (Fin m ⊕ Fin q) → ℝ) : LocalCoord m q :=
  splitScore (WithLp.toLp 2 w)

theorem tested_coordinate_law (m : ℕ) (i : Fin q) :
    HasLaw (fun w => (scoreLimit m q w).2 i) (gaussianReal 0 1) (scoreGaussian m q) :=
  (measurePreserving_eval (fun _ : Fin m ⊕ Fin q => gaussianReal 0 1) (.inr i)).hasLaw

theorem tested_coordinate_independence (m q : ℕ) :
    iIndepFun (fun i w => (scoreLimit m q w).2 i) (scoreGaussian m q) := by
  have h : iIndepFun (fun (i : Fin m ⊕ Fin q) w => w i) (scoreGaussian m q) :=
    iIndepFun_pi (X := fun _ => id) (μ := fun _ => gaussianReal 0 1)
      (fun _ => aemeasurable_id)
  exact h.precomp (g := Sum.inr) Sum.inr_injective

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ScoreSpace m q}

def normalizedScore (X : ℕ → Ω → ScoreSpace m q) (n : ℕ) (ω : Ω) :=
  splitScore ((√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X i ω)

theorem score_clt
    (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hcov : ∀ i j, cov[fun ω => X 0 ω i, fun ω => X 0 ω j; P] = (1 : Matrix _ _ ℝ) i j)
    (hind : iIndepFun X P) (heq : ∀ k, IdentDistrib (X k) (X 0) P P) :
    TendstoInDistribution (normalizedScore X) atTop (scoreLimit m q)
      (fun _ => P) (scoreGaussian m q) := by
  have hz : HasLaw (WithLp.toLp 2) (stdGaussian (ScoreSpace m q)) (scoreGaussian m q) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have h := tendstoInDistribution_inv_sqrt_smul_sum_stdGaussian hz hmean hcov hind heq
  exact h.continuous_comp (g := splitScore) (by unfold splitScore; fun_prop)

/-- General regular iid Wilks theorem for nested models in local charts.
    The CLT and limiting law are conclusions. -/
theorem wilks_iid_lan {Θ : Type*} {L : ℕ → Ω → Θ → ℝ} {H : Set Θ}
    {φ : ℕ → Θ → LocalCoord m q} {base : ℕ → Ω → ℝ} (hq : 0 < q)
    (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hcov : ∀ i j, cov[fun ω => X 0 ω i, fun ω => X 0 ω j; P] = (1 : Matrix _ _ ℝ) i j)
    (hind : iIndepFun X P) (heq : ∀ k, IdentDistrib (X k) (X 0) P P)
    (chart : ∀ R, 0 < R → ∀ᶠ n in atTop, CoversNull (φ n) H R)
    (lan : UniformLAN P L φ (normalizedScore X) base)
    (peaks : LocalizedMaxima P L φ H)
    (hm : ∀ n, AEMeasurable (lrSeq L H n) P) :
    TendstoInDistribution (lrSeq L H) atTop (fun w => sumSquares (scoreLimit m q w).2)
      (fun _ => P) (scoreGaussian m q) ∧
    HasLaw (fun w => sumSquares (scoreLimit m q w).2) (chi q) (scoreGaussian m q) :=
  wilks_lan hq chart lan peaks (score_clt hmean hcov hind heq)
    (tested_coordinate_law m) (tested_coordinate_independence m q) hm

/-- Concave iid version with directional information convergence. -/
theorem wilks_iid {L : ℕ → Ω → LocalCoord m q → ℝ} (hq : 0 < q)
    (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hcov : ∀ i j, cov[fun ω => X 0 ω i, fun ω => X 0 ω j; P] = (1 : Matrix _ _ ℝ) i j)
    (hind : iIndepFun X P) (heq : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hc : ∀ n ω, Continuous (L n ω)) (hl : ∀ n ω, ConcaveOn ℝ univ (L n ω))
    (info : InformationLimit P L (normalizedScore X))
    (hm : ∀ n, AEMeasurable (lrSeq L (coordinateNull m q) n) P) :
    TendstoInDistribution (lrSeq L (coordinateNull m q)) atTop
      (fun w => sumSquares (scoreLimit m q w).2) (fun _ => P) (scoreGaussian m q) ∧
    HasLaw (fun w => sumSquares (scoreLimit m q w).2) (chi q) (scoreGaussian m q) :=
  wilks_of_curvature hq hc hl info (score_clt hmean hcov hind heq)
    (tested_coordinate_law m) (tested_coordinate_independence m q) hm

end Series
end
end
