module

public import Series.Connections
public import Series.Laplace

@[expose] public section
noncomputable section
namespace Series

open MeasureTheory ProbabilityTheory Filter Set

open scoped Topology

/-- An open interval about zero is enough. Continue both transforms to a strip,
    then restrict to the imaginary axis to identify the laws. -/
theorem law_of_mgf_left {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hx : AEMeasurable X P) (hy : AEMeasurable Y Q)
    {r : ℝ} (hr : 0 < r)
    (hi : Iio r ⊆ integrableExpSet X P) (hj : Iio r ⊆ integrableExpSet Y Q)
    (h : ∀ t < r, mgf X P t = mgf Y Q t) : P.map X = Q.map Y := by
  let S := {z : ℂ | z.re < r}
  have ha : AnalyticOnNhd ℂ (complexMGF X P) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => interior_maximal hi isOpen_Iio hz)
  have hb : AnalyticOnNhd ℂ (complexMGF Y Q) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => interior_maximal hj isOpen_Iio hz)
  have hs : IsPreconnected S :=
    ((convex_Iio (𝕜 := ℝ) r).linear_preimage Complex.reLm).isPreconnected
  have eq : EqOn (complexMGF X P) (complexMGF Y Q) S := by
    refine ha.eqOn_of_preconnected_of_frequently_eq hb hs
      (z₀ := ((0:ℝ):ℂ)) (by simpa [S] using hr) ?_
    have he : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF X P x = complexMGF Y Q x := by
      apply Filter.Eventually.frequently
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with x hx'
      rw [complexMGF_ofReal, complexMGF_ofReal, h x hx']
    rw [frequently_iff_seq_forall] at he ⊢
    obtain ⟨xs,ht,hxs⟩ := he
    refine ⟨fun n => xs n, ?_, fun n => hxs n⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    exact ⟨Filter.tendsto_ofReal_iff.mpr ht.1, by simpa using ht.2⟩
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hx, ← complexMGF_mul_I hy]
  exact eq (by simpa [S] using hr)

/-- SciCompR 7.3. The finite independent sum has the asserted distribution. -/
theorem chi_square_sum_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (ν : ι → ℝ) (hv : ∀ i, 0 < ν i)
    (hx : ∀ i, HasLaw (X i) (chi (ν i)) P) (hi : iIndepFun X P) :
    HasLaw (∑ i, X i) (chi (∑ i, ν i)) P := by
  have hm := Finset.aemeasurable_sum (f := X) Finset.univ (fun i _ => (hx i).aemeasurable)
  have hν := Finset.sum_pos (s := Finset.univ) (fun i _ => hv i) Finset.univ_nonempty
  let _ : IsProbabilityMeasure P := hi.isProbabilityMeasure
  let _ : IsProbabilityMeasure (chi (∑ i, ν i)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have he (t : ℝ) (ht : t < 1/2) := chi_square_sum_mgf ν hv hx hi ht
  have hp (t : ℝ) (ht : t < 1/2) : 0 < mgf id (chi (∑ i, ν i)) t := by
    rw [chi, gamma_scale_mgf (by positivity) (by norm_num) ht]
    exact Real.rpow_pos_of_pos (by linarith) _
  refine ⟨hm, ?_⟩
  suffices P.map (∑ i, X i) = (chi (∑ i, ν i)).map id by simpa using this
  apply law_of_mgf_left hm aemeasurable_id (by norm_num : (0:ℝ) < 1/2) _ _ he
  · intro t ht
    exact Classical.byContradiction fun hn => (hp t ht).ne' ((he t ht).symm.trans (mgf_undef hn))
  · intro t ht
    exact Classical.byContradiction fun hn => (hp t ht).ne' (mgf_undef hn)

/- SciCompR 5.1. Tilt both functions by exp (-(c+1)t) to obtain finite
   measures.  Their real MGFs agree on (-∞, 1). -/
open Real

theorem laplace_positive_ae {c : ℝ} {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (pf : ∀ t, 0 ≤ f t) (pg : ∀ t, 0 ≤ g t)
    (hf : ∀ s > c, IntegrableOn (fun t => exp (-s*t)*f t) (Ioi (0:ℝ)))
    (hg : ∀ s > c, IntegrableOn (fun t => exp (-s*t)*g t) (Ioi (0:ℝ)))
    (h : ∀ s > c, lap s f = lap s g) :
    f =ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let w (a : ℝ → ℝ) (t : ℝ) := ENNReal.ofReal (exp (-(c+1)*t)*a t)
  have prep (a : ℝ → ℝ) (ma : Measurable a) (pa : ∀ t, 0 ≤ a t)
      (ha : ∀ s > c, IntegrableOn (fun t => exp (-s*t)*a t) (Ioi (0:ℝ))) :
      IsFiniteMeasure (μ.withDensity (w a)) ∧
      Iio 1 ⊆ integrableExpSet id (μ.withDensity (w a)) ∧
      ∀ u : ℝ, mgf id (μ.withDensity (w a)) u = lap (c+1-u) a := by
    have mw : Measurable (w a) := by unfold w; fun_prop
    have hw : ∀ᵐ t ∂μ, w a t < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have eq (u t : ℝ) : (w a t).toReal • exp (u * id t) = exp (-(c+1-u)*t)*a t := by
      unfold w
      rw [ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le (pa t)), smul_eq_mul, id,
        mul_right_comm, ← exp_add]
      ring_nf
    refine ⟨isFiniteMeasure_withDensity ?_, ?_, ?_⟩
    · have hi : Integrable (fun t => exp (-(c+1)*t)*a t) μ := ha (c+1) (by linarith)
      exact (lintegral_ofReal_ne_top_iff_integrable hi.1 (ae_of_all _ fun t =>
        mul_nonneg (exp_pos _).le (pa t))).mpr hi
    · intro u hu
      change Integrable (fun t => exp (u * id t)) (μ.withDensity (w a))
      rw [integrable_withDensity_iff_integrable_smul' mw hw]
      simp_rw [eq]
      exact ha _ (by have : u < 1 := hu; linarith)
    · intro u
      rw [mgf, integral_withDensity_eq_integral_toReal_smul mw hw]
      simp_rw [eq]
      rfl
  obtain ⟨ifin,hi,he⟩ := prep f mf pf hf
  obtain ⟨jfin,hj,he'⟩ := prep g mg pg hg
  have hm := law_of_mgf_left (aemeasurable_id (μ := μ.withDensity (w f)))
    (aemeasurable_id (μ := μ.withDensity (w g))) zero_lt_one hi hj
    (fun u hu => by rw [he, he', h _ (by linarith)])
  simp only [Measure.map_id] at hm
  have hw := (withDensity_eq_iff_of_sigmaFinite
    (μ := μ) (f := w f) (g := w g) (by unfold w; fun_prop) (by unfold w; fun_prop)).mp hm
  filter_upwards [hw] with t ht
  have eq := congrArg ENNReal.toReal ht
  simp only [w, ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le (pf t)),
    ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le (pg t))] at eq
  exact mul_left_cancel₀ (exp_pos _).ne' eq

/-- Lerch uniqueness at every common continuity point, including zero.
    Absolute convergence on the half-line is stated explicitly. -/
theorem lerch_uniqueness {c : ℝ} {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ s > c, IntegrableOn (fun t => exp (-s*t)*f t) (Ioi (0:ℝ)))
    (hg : ∀ s > c, IntegrableOn (fun t => exp (-s*t)*g t) (Ioi (0:ℝ)))
    (h : ∀ s > c, lap s f = lap s g) {t : ℝ} (ht : 0 ≤ t)
    (cf : ContinuousWithinAt f (Ici 0) t) (cg : ContinuousWithinAt g (Ici 0) t) :
    f t = g t := by
  let F (u : ℝ → ℝ) (x : ℝ) := u x + |f x| + |g x|
  have ia (u : ℝ → ℝ) (s : ℝ)
      (hu : IntegrableOn (fun t => exp (-s*t)*u t) (Ioi (0:ℝ))) :
      IntegrableOn (fun t => exp (-s*t)*|u t|) (Ioi (0:ℝ)) := by
    simpa only [IntegrableOn, abs_mul, abs_of_pos (exp_pos _)] using hu.abs
  have prep (u : ℝ → ℝ)
      (hu : ∀ s > c, IntegrableOn (fun t => exp (-s*t)*u t) (Ioi (0:ℝ))) (s : ℝ) (hs : c < s) :
      IntegrableOn (fun t => exp (-s*t)*F u t) (Ioi (0:ℝ)) ∧
      lap s (F u) = lap s u + lap s (fun x => |f x|) + lap s (fun x => |g x|) := by
    have hi := ia f s (hf s hs)
    have hj := ia g s (hg s hs)
    have hu' := hu s hs
    simp only [lap, F, mul_add]
    exact ⟨(hu'.add hi).add hj, by
      rw [← integral_add hu' hi]
      exact integral_add (hu'.add hi) hj⟩
  have he := laplace_positive_ae (c := c) (f := F f) (g := F g)
    (by unfold F; fun_prop) (by unfold F; fun_prop)
    (fun x => by unfold F; linarith [neg_le_abs (f x), abs_nonneg (g x)])
    (fun x => by unfold F; linarith [neg_le_abs (g x), abs_nonneg (f x)])
    (fun s hs => (prep f hf s hs).1) (fun s hs => (prep g hg s hs).1)
    (fun s hs => by rw [(prep f hf s hs).2, (prep g hg s hs).2, h s hs])
  have hd := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp he)
  by_contra hn
  have hv := (cf.sub cg).tendsto.eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨x,hx,hl,hr⟩ := hd.exists_between (show t < t+ε by linarith)
  have hx' : F f x = F g x := hx (lt_of_le_of_lt ht hl)
  have hmem : x ∈ U := hball (by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]; linarith)
  exact hu ⟨hmem, ht.trans hl.le⟩ (by simp only [F] at hx'; exact sub_eq_zero.mpr (by linarith))

/-- A compact initial interval and an exponential bound on the tail suffice. -/
theorem laplace_of_exp_bound {c T M s : ℝ} {f : ℝ → ℝ} (mf : Measurable f)
    (ht : 0 ≤ T) (hl : IntegrableOn f (Icc 0 T)) (hb : ∀ x > T, |f x| ≤ M*exp (c*x))
    (hs : c < s) : IntegrableOn (fun t => exp (-s*t)*f t) (Ioi (0:ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi ht]
  apply IntegrableOn.union
  · have h := hl.mul_continuousOn (g' := fun x => exp (-s*x)) (by fun_prop) isCompact_Icc
    simpa only [mul_comm] using h.mono_set Ioc_subset_Icc_self
  · have hi : IntegrableOn (fun x => M * exp ((c-s)*x)) (Ioi T) :=
      (integrableOn_exp_mul_Ioi (sub_neg.mpr hs) T).const_mul M
    apply Integrable.mono' hi (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), sub_mul, sub_eq_add_neg,
      Real.exp_add, ← neg_mul]
    calc
      _ ≤ exp (-s*x) * (M * exp (c*x)) := mul_le_mul_of_nonneg_left (hb x hx) (exp_pos _).le
      _ = _ := by ring

theorem lerch_exp_order {c T A B : ℝ} {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (ht : 0 ≤ T) (lf : IntegrableOn f (Icc 0 T)) (lg : IntegrableOn g (Icc 0 T))
    (bf : ∀ x > T, |f x| ≤ A*exp (c*x)) (bg : ∀ x > T, |g x| ≤ B*exp (c*x))
    (h : ∀ s > c, lap s f = lap s g) {t : ℝ} (hp : 0 ≤ t)
    (cf : ContinuousWithinAt f (Ici 0) t) (cg : ContinuousWithinAt g (Ici 0) t) :
    f t = g t :=
  lerch_uniqueness mf mg (fun _ => laplace_of_exp_bound mf ht lf bf)
    (fun _ => laplace_of_exp_bound mg ht lg bg) h hp cf cg

end Series
end
end
