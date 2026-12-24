module

public import Series.LawUniqueness
public import Series.Inference

@[expose] public section
noncomputable section
namespace Series

open Real MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Identify a chi-square law by its transform on the half-line t < 1/2. -/
theorem chi_of_mgf {X : Ω → ℝ} (hm : AEMeasurable X P)
    {ν : ℝ} (hv : 0 < ν) (h : ∀ t : ℝ, t < 1/2 → mgf X P t = (1-2*t)^(-(ν/2))) :
    HasLaw X (chi ν) P := by
  let _ : IsProbabilityMeasure (chi ν) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have e (t : ℝ) (ht : t < 1/2) : mgf id (chi ν) t = (1-2*t)^(-(ν/2)) :=
    gamma_scale_mgf (by positivity) (by norm_num) ht
  have hp (t : ℝ) (ht : t < 1/2) : 0 < (1-2*t)^(-(ν/2)) :=
    Real.rpow_pos_of_pos (by linarith) _
  refine ⟨hm, ?_⟩
  suffices P.map X = (chi ν).map id by simpa using this
  apply law_of_mgf_left hm aemeasurable_id (by norm_num : (0:ℝ) < 1/2) _ _
    (fun t ht => (h t ht).trans (e t ht).symm)
  · intro t ht
    exact Classical.byContradiction fun hn => (hp t ht).ne' ((h t ht).symm.trans (mgf_undef hn))
  · intro t ht
    exact Classical.byContradiction fun hn => (hp t ht).ne' ((e t ht).symm.trans (mgf_undef hn))

theorem standard_square_law :
    HasLaw (fun x : ℝ => x^2) (chi 1) (gaussianReal 0 1) := by
  apply chi_of_mgf (by fun_prop) zero_lt_one
  intro t ht
  have ha : 0 < 1-2*t := by linarith
  have hb : 0 < 1/2-t := by linarith
  rw [mgf, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e (x : ℝ) : gaussianPDFReal 0 1 x • exp (t*x^2) =
      (√(2*π))⁻¹ * exp (-(1/2-t)*x^2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
  rw [inv_mul_eq_div, ← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
  congr 1
  field_simp

omit [IsProbabilityMeasure P] in
theorem gaussian_standardize {v : NNReal} (hv : 0 < v) {μ : ℝ} {X : Ω → ℝ}
    (hx : HasLaw X (gaussianReal μ v) P) :
    HasLaw (fun ω => (X ω-μ)/√(v:ℝ)) (gaussianReal 0 1) P := by
  have h := gaussianReal_div_const (gaussianReal_sub_const hx μ) (√(v:ℝ))
  have e : (NNReal.mk (√(v:ℝ)^2) (sq_nonneg _)) = v := by
    ext; exact Real.sq_sqrt v.2
  rw [sub_self,zero_div,e,div_self hv.ne'] at h
  exact h

variable {n : ℕ} {μ : ℝ} {v : NNReal} {X : Fin n → Ω → ℝ}

theorem mean_standard_law (hn : 0 < n) (hv : 0 < v)
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P) :
    HasLaw (fun ω => (avg X ω-μ)/√((v:ℝ)/n)) (gaussianReal 0 1) P := by
  have h : 0 < (v:ℝ)/n := by positivity
  have hm := gaussian_standardize (Real.toNNReal_pos.mpr h) (gaussian_avg hn hx hi)
  rwa [Real.coe_toNNReal _ h.le] at hm

/-- CTDA 9.11 and PMx 9.1, the exact one-parameter normal case with known variance. -/
theorem normal_lr_chi_square (hn : 0 < n) (hv : 0 < v)
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P) :
    HasLaw (fun ω => normalCost n (∑ i, (X i ω-μ)^2) v - normalCost n (rss X ω) v)
      (chi 1) P := by
  apply (standard_square_law.comp (mean_standard_law hn hv hx hi)).congr
  exact ae_of_all _ fun ω => known_variance_lr hn (fun i => X i ω) μ (by exact_mod_cast hv)

omit [IsProbabilityMeasure P] in
theorem normal_total_law (hn : 0 < n) (hv : 0 < v)
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P) :
    HasLaw (fun ω => (∑ i, (X i ω-μ)^2)/(v:ℝ)) (chi n) P := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let Y := fun i ω => ((X i ω-μ)/√(v:ℝ))^2
  have hy (i) : HasLaw (Y i) (chi 1) P := standard_square_law.comp (gaussian_standardize hv (hx i))
  have hyi : iIndepFun Y P := hi.comp (fun _ x => ((x-μ)/√(v:ℝ))^2) (by intro i; fun_prop)
  have e := chi_square_sum_law (fun _ : Fin n => 1) (fun _ => zero_lt_one) hy hyi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one] at e
  apply e.congr
  apply ae_of_all
  intro ω
  simp only [Finset.sum_apply,Y,div_pow,Real.sq_sqrt (show 0 ≤ (v:ℝ) from v.2),Finset.sum_div]

set_option maxHeartbeats 500000 in
/-- SciCompR 7.7. Independence permits cancellation of the mean's MGF.
    The chi-square premise on the residual sum is thereby removed. -/
theorem sample_residual_law (hn : 2 ≤ n) (hv : 0 < v)
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P) :
    HasLaw (fun ω => rss X ω / (v:ℝ)) (chi ((n:ℝ)-1)) P := by
  have hn₀ : 0 < n := by omega
  have hn₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  let A := fun ω => ((avg X ω-μ)/√((v:ℝ)/n))^2
  let B := fun ω => rss X ω/(v:ℝ)
  let C := fun ω => (∑ i, (X i ω-μ)^2)/(v:ℝ)
  have ha : HasLaw A (chi 1) P := standard_square_law.comp (mean_standard_law hn₀ hv hx hi)
  have hc : HasLaw C (chi n) P := normal_total_law hn₀ hv hx hi
  have hp : IndepFun A B P := (mean_residual_indep hn₀ hx hi).comp
    (φ := fun x : ℝ => ((x-μ)/√((v:ℝ)/n))^2)
    (ψ := fun x : Fin n → ℝ => (∑ i, (x i)^2)/(v:ℝ)) (by fun_prop) (by fun_prop)
  have ham := ha.aemeasurable
  have hm := (gaussian_avg hn₀ hx hi).aemeasurable
  have hbm : AEMeasurable B P :=
    (Finset.aemeasurable_fun_sum Finset.univ (f := fun i ω => (X i ω-avg X ω)^2)
      (fun i _ => ((hx i).aemeasurable.sub hm).pow_const 2)).div_const _
  have he : C = A+B := by
    funext ω
    simp only [A,B,C,Pi.add_apply,div_pow,Real.sq_sqrt (by positivity : 0 ≤ (v:ℝ)/n)]
    rw [centered_ss_shift hn₀ (fun i => X i ω) μ]
    change (rss X ω + n * (avg X ω-μ)^2)/(v:ℝ) =
      (avg X ω-μ)^2/((v:ℝ)/n) + rss X ω/v
    field_simp; ring
  apply chi_of_mgf hbm (sub_pos.mpr hn₁)
  intro t ht
  have h₀ : 0 < 1-2*t := by linarith
  have e {Y : Ω → ℝ} {d : ℝ} (hd : 0 < d) (hy : HasLaw Y (chi d) P) :
      mgf Y P t = (1-2*t)^(-(d/2)) := by
    rw [← mgf_id_map hy.aemeasurable, hy.map_eq, chi,
      gamma_scale_mgf (by positivity) (by norm_num) ht]
  have hc' := e (by positivity) hc
  have ma : AEStronglyMeasurable (fun w => exp (t * A w)) P := by fun_prop
  have mb : AEStronglyMeasurable (fun w => exp (t * B w)) P := by fun_prop
  rw [he, hp.mgf_add ma mb, e zero_lt_one ha] at hc'
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos h₀ (-(1/2:ℝ))).ne'
  rw [hc', ← Real.rpow_add h₀]
  congr 1; ring

set_option maxHeartbeats 500000 in
theorem gaussian_student_law (hn : 2 ≤ n) (hv : 0 < v)
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P) :
    HasLaw (fun ω => (avg X ω-μ)/√((rss X ω/((n:ℝ)-1))/n)) (studentLaw ((n:ℝ)-1)) P := by
  have hn₀ : 0 < n := by omega
  have hn₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hz := mean_standard_law hn₀ hv hx hi
  have hu := sample_residual_law hn hv hx hi
  have hp : IndepFun (fun ω => (avg X ω-μ)/√((v:ℝ)/n)) (fun ω => rss X ω / (v:ℝ)) P :=
    (mean_residual_indep hn₀ hx hi).comp
      (φ := fun x : ℝ => (x-μ)/√((v:ℝ)/n))
      (ψ := fun x : Fin n → ℝ => (∑ i, (x i)^2)/(v:ℝ)) (by fun_prop) (by fun_prop)
  have h := (indepFun_iff_hasLaw_prodMk_prod hz hu).mp hp
  have h' : HasLaw (fun ω => ((avg X ω-μ)/√((v:ℝ)/n))/√(rss X ω/v/((n:ℝ)-1)))
      (studentLaw ((n:ℝ)-1)) P :=
    (hasLaw_map (X := fun p : ℝ × ℝ => p.1 / √(p.2 / ((n:ℝ)-1))) (by fun_prop)).comp h
  apply h'.congr
  apply ae_of_all
  intro ω
  dsimp only
  rw [div_div (avg X ω-μ), ← Real.sqrt_mul (by positivity : 0 ≤ (v:ℝ)/n)]
  have hd := sub_pos.mpr hn₁
  congr 2
  field_simp

/-- SciCompR 7.9. The sample-variance ratio from two independent normal samples. -/
theorem gaussian_f_law {m : ℕ} {Y : Fin m → Ω → ℝ} {μ' : ℝ} {w : NNReal}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hv : 0 < v) (hw : 0 < w)
    (hx : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hi : iIndepFun X P)
    (hy : ∀ i, HasLaw (Y i) (gaussianReal μ' w) P) (hj : iIndepFun Y P)
    (hxy : IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) P) :
    HasLaw (fun ω => ((rss X ω/((n:ℝ)-1))/(rss Y ω/((m:ℝ)-1))) * ((w:ℝ)/v))
      (ratioLaw ((n:ℝ)-1) ((m:ℝ)-1)) P := by
  have hn' : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hm' : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  refine f_pivot (X := fun ω => rss X ω/((n:ℝ)-1)) (Y := fun ω => rss Y ω/((m:ℝ)-1))
    (a := v) (b := w) hn' hm' ?_ ?_ ?_
  · simp_rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn'.ne']
    exact sample_residual_law hn hv hx hi
  · simp_rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm'.ne']
    exact sample_residual_law hm hw hy hj
  · simp_rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn'.ne',mul_div_cancel_left₀ _ hm'.ne']
    exact hxy.comp
      (φ := fun x : Fin n → ℝ => (∑ i, (x i - (∑ j, x j)/n)^2)/(v:ℝ))
      (ψ := fun x : Fin m → ℝ => (∑ i, (x i - (∑ j, x j)/m)^2)/(w:ℝ))
      (by fun_prop) (by fun_prop)

end Series
end
end
