module

public import Series.PMx
public import Series.Likelihood

@[expose] public section
noncomputable section
namespace Series

open MeasureTheory Real

/- PMx 20.3–20.4. Negative binomial with mean m and positive shape r. -/
def nbMass (m r : ℝ) (y : ℕ) :=
  Gamma (y+r) / (Gamma (y+1) * Gamma r) * (r/(r+m))^r * (m/(r+m))^y

theorem nb_positive {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (y : ℕ) :
    0 < nbMass m r y := by
  have ha := Gamma_pos_of_pos (show 0 < (y:ℝ)+r by positivity)
  have hb := Gamma_pos_of_pos (show 0 < (y:ℝ)+1 by positivity)
  have hc := Gamma_pos_of_pos hr
  unfold nbMass; positivity

theorem nb_logpmf {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (y : ℕ) :
    log (nbMass m r y) =
      log (Gamma (y+r)) - log (Gamma (y+1)) - log (Gamma r) +
      r*log (r/(r+m)) + y*log (m/(r+m)) := by
  have ha := Gamma_pos_of_pos (show 0 < (y:ℝ)+r by positivity)
  have hb := Gamma_pos_of_pos (show 0 < (y:ℝ)+1 by positivity)
  have hc := Gamma_pos_of_pos hr
  rw [nbMass, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div ha.ne' (by positivity),
    log_mul hb.ne' hc.ne', log_rpow (by positivity), log_pow]
  ring

theorem nb_successor {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (y : ℕ) :
    nbMass m r (y+1) / nbMass m r y = (y+r)/(y+1) * (m/(r+m)) := by
  have ha := Gamma_pos_of_pos (show 0 < (y:ℝ)+r by positivity)
  have hb := Gamma_pos_of_pos (show 0 < (y:ℝ)+1 by positivity)
  have hc := Gamma_pos_of_pos hr
  unfold nbMass
  rw [Nat.cast_succ, show (y:ℝ)+1+r = y+r+1 by ring, Gamma_add_one (by positivity),
    Gamma_add_one (show (y:ℝ)+1 ≠ 0 by positivity), pow_succ]
  field_simp

theorem nb_geometric {m : ℝ} (y : ℕ) :
    nbMass m 1 y = 1/(1+m) * (m/(1+m))^y := by
  rw [nbMass, Gamma_one, mul_one, div_self (Gamma_pos_of_pos (by positivity)).ne', rpow_one, one_mul]

theorem nb_geometric_normalized {m : ℝ} (hm : 0 < m) : HasSum (nbMass m 1) 1 := by
  have h : m/(1+m) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs := (hasSum_geometric_of_lt_one (by positivity) h).mul_left (1/(1+m))
  rw [show 1-m/(1+m) = 1/(1+m) by field_simp; ring,
    mul_inv_cancel₀ (by positivity)] at hs
  simpa only [show nbMass m 1 = fun y => 1/(1+m)*(m/(1+m))^y from funext (nb_geometric (m := m))] using hs

/- PMx 22.1, PKwR 3.5. Single Poisson observation, parametrized by its mean. -/
theorem poisson_score {m : ℝ} (hm : 0 < m) (y : ℝ) :
    HasDerivAt (fun x => y*log x - x - log (Gamma (y+1))) (y/m-1) m ∧
    HasDerivAt (fun x => y/x-1) (-(y/m^2)) m := by
  constructor
  · convert ((((hasDerivAt_id' m).log hm.ne').const_mul y).sub
      (hasDerivAt_id' m)).sub_const (log (Gamma (y+1))) using 1
    ring
  · convert ((hasDerivAt_const m y).div (hasDerivAt_id' m) hm.ne').sub_const 1 using 1
    ring

theorem poisson_information {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) {m : ℝ} (hm : 0 < m) (he : (∫ x, Y x ∂P) = m) :
    (∫ x, -(deriv (fun z => Y x/z-1) m) ∂P) = 1/m := by
  simp_rw [(poisson_score hm _).2.deriv,neg_neg]
  rw [integral_div,he]; field_simp

/-- PMx 22.2. In a scalar response model both components are nonnegative. -/
theorem scalar_information {v : ℝ} (hv : 0 < v) (dm dv : ℝ) :
    0 ≤ dm^2/v + 1/2*(dv/v)^2 ∧
      (dm^2/v + 1/2*(dv/v)^2 = 0 ↔ dm = 0 ∧ dv = 0) := by
  refine ⟨by positivity, ?_⟩
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [div_eq_zero_iff,hv.ne']

theorem design_information {ι : Type*} [Fintype ι] (v a b : ι → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i, ((a i)^2/v i + 1/2*(b i/v i)^2)) = 0 ↔ ∀ i, a i = 0 ∧ b i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (scalar_information (hv i) (a i) (b i)).1)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i => (scalar_information (hv i) (a i) (b i)).2

end Series
end
end
