module

public import Series.Compartments
public import Series.PKExposure

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory

/- PKwR 7.15 and 8.16–8.18. Recombine two forced exponential modes. -/
def modeCentral (α β c : ℝ) (U V : ℝ → ℝ) (t : ℝ) :=
  ((α-c)*U t + (c-β)*V t)/(α-β)

def modePeripheral (α β b : ℝ) (U V : ℝ → ℝ) (t : ℝ) :=
  b*(V t - U t)/(α-β)

theorem forced_modes {a b c α β t F : ℝ} {U V : ℝ → ℝ}
    (hs : α+β = a+b+c) (hp : α*β = a*c) (h : β < α)
    (hu : HasDerivAt U (F-α*U t) t) (hv : HasDerivAt V (F-β*V t) t) :
    let X := modeCentral α β c U V
    let Y := modePeripheral α β b U V
    HasDerivAt X (F+c*Y t-(a+b)*X t) t ∧ HasDerivAt Y (b*X t-c*Y t) t := by
  dsimp only
  have hd := sub_pos.mpr h
  constructor
  · convert (((hu.const_mul (α-c)).add (hv.const_mul (c-β))).div_const (α-β)) using 1
    · rfl
    unfold modeCentral modePeripheral
    field_simp
    have ea : α^2 - (a+b+c)*α + a*c = 0 := by rw [← hs, ← hp]; ring
    have eb : β^2 - (a+b+c)*β + a*c = 0 := by rw [← hs, ← hp]; ring
    linear_combination U t * ea - V t * eb
  · convert (((hv.sub hu).const_mul b).div_const (α-β)) using 1
    · rfl
    unfold modeCentral modePeripheral; ring

theorem oral_two_pool {a b c α β k : ℝ} (hs : α+β = a+b+c)
    (hp : α*β = a*c) (h : β < α) (ha : k ≠ α) (hb : k ≠ β) (D t : ℝ) :
    let A := fun u => D*decay k u
    let X := modeCentral α β c (oral D k α) (oral D k β)
    let Y := modePeripheral α β b (oral D k α) (oral D k β)
    A 0 = D ∧ X 0 = 0 ∧ Y 0 = 0 ∧ HasDerivAt A (-k*A t) t ∧
      HasDerivAt X (k*A t+c*Y t-(a+b)*X t) t ∧ HasDerivAt Y (b*X t-c*Y t) t := by
  dsimp only
  exact ⟨(bolus_solution D k t).1, by simp [modeCentral,oral,decay],
    by simp [modePeripheral,oral,decay], (bolus_solution D k t).2,
    forced_modes hs hp h (bateman_solution D k α t ha).2 (bateman_solution D k β t hb).2⟩

/-- Simultaneous bolus, infusion and first-order absorption. -/
def forcedMode (X R D k r t : ℝ) :=
  X*decay r t + R/r*(1-decay r t) + oral D k r t

theorem mixed_two_pool {a b c α β k : ℝ} (hs : α+β = a+b+c)
    (hp : α*β = a*c) (h : β < α) (hb : 0 < β)
    (h₁ : k ≠ α) (h₂ : k ≠ β) (B R D t : ℝ) :
    let U := forcedMode B R D k α
    let V := forcedMode B R D k β
    let X := modeCentral α β c U V
    let Y := modePeripheral α β b U V
    X 0 = B ∧ Y 0 = 0 ∧ HasDerivAt X (R+k*D*decay k t+c*Y t-(a+b)*X t) t ∧
      HasDerivAt Y (b*X t-c*Y t) t := by
  dsimp only
  refine ⟨?_, by simp [modePeripheral,forcedMode,oral,decay], forced_modes hs hp h
    (infusion_absorption (hb.trans h) h₁ B R D t).2 (infusion_absorption hb h₂ B R D t).2⟩
  have hd := sub_pos.mpr h
  simp [modeCentral,forcedMode,oral,decay]
  field_simp; ring

theorem mixed_pool_balance {X Y A : ℝ → ℝ} {k t R a b c : ℝ}
    (ha : HasDerivAt A (-k*A t) t)
    (hx : HasDerivAt X (R+k*A t+c*Y t-(a+b)*X t) t)
    (hy : HasDerivAt Y (b*X t-c*Y t) t) :
    HasDerivAt (fun u => A u+X u+Y u) (R-a*X t) t := by
  convert (ha.add hx).add hy using 1; ring

end Series
end
end
