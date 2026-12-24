module

public import Series.WilksIID

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory Filter Set

open scoped Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {T : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {ν : ℝ}

theorem chi_continuity (ν x : ℝ) : chi ν {x} = 0 := by
  unfold chi gammaMeasure
  exact withDensity_absolutelyContinuous volume _ (measure_singleton _)

/-- Both strict and inclusive cutoffs may be used at a continuous limit law. -/
theorem chi_event_limit (h : TendstoInDistribution T atTop Y (fun _ => P) Q)
    (hy : HasLaw Y (chi ν) Q) {E : Set ℝ} (hE : MeasurableSet E)
    (hb : chi ν (frontier E) = 0) :
    Tendsto (fun n => P.real {ω | T n ω ∈ E}) atTop (𝓝 ((chi ν).real E)) := by
  have hz : Q.map Y = chi ν := hy.map_eq
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (E := E) (show Q.map Y (frontier E) = 0 by rw [hz,hb])
  change Tendsto (fun n => P.map (T n) E) atTop (𝓝 (Q.map Y E)) at he
  rw [← hz]
  apply (ENNReal.tendsto_toReal (measure_ne_top (Q.map Y) E) |>.comp he).congr'
  exact .of_forall fun n => by
    simp only [Function.comp_apply, Measure.map_apply_of_aemeasurable
      (h.forall_aemeasurable n) hE, measureReal_def]; rfl

theorem wilks_rejection_limit (h : TendstoInDistribution T atTop Y (fun _ => P) Q)
    (hy : HasLaw Y (chi ν) Q) (c : ℝ) :
    Tendsto (fun n => P.real {ω | c < T n ω}) atTop (𝓝 ((chi ν).real (Ioi c))) ∧
    Tendsto (fun n => P.real {ω | c ≤ T n ω}) atTop (𝓝 ((chi ν).real (Ici c))) :=
  ⟨chi_event_limit h hy measurableSet_Ioi (by rw [frontier_Ioi,chi_continuity]),
   chi_event_limit h hy measurableSet_Ici (by rw [frontier_Ici,chi_continuity])⟩

theorem wilks_level {α c : ℝ} (h : TendstoInDistribution T atTop Y (fun _ => P) Q)
    (hy : HasLaw Y (chi ν) Q) (hc : (chi ν).real (Ioi c) = α) :
    Tendsto (fun n => P.real {ω | c < T n ω}) atTop (𝓝 α) :=
  hc ▸ (wilks_rejection_limit h hy c).1

end Series
end
end
