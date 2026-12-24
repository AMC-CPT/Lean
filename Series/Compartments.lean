module

public import Series.PK
public import Series.LinearAlgebra

@[expose] public section
noncomputable section
namespace Series

open Real Matrix

/- PKwR 7.7–7.10. Central and peripheral amounts after a bolus. -/
def central (D α β c t : ℝ) :=
  D/(α-β)*((α-c)*decay α t + (c-β)*decay β t)
def peripheral (D α β b t : ℝ) :=
  D/(α-β)*b*(decay β t - decay α t)

theorem two_pool_solution {a b c α β : ℝ} (hs : α + β = a+b+c)
    (hp : α*β = a*c) (hne : β < α) (D t : ℝ) :
    let X := central D α β c
    let Y := peripheral D α β b
    X 0 = D ∧ Y 0 = 0 ∧ HasDerivAt X (c*Y t - b*X t - a*X t) t ∧
      HasDerivAt Y (b*X t - c*Y t) t := by
  dsimp only
  have hn := sub_pos.mpr hne
  refine ⟨?_,by simp [peripheral,decay],?_,?_⟩
  · simp only [central, decay, mul_zero, exp_zero, mul_one]
    field_simp; ring
  · convert ((((decay_deriv α t).const_mul (α-c)).add
      ((decay_deriv β t).const_mul (c-β))).const_mul (D/(α-β))) using 1
    · rfl
    unfold central peripheral
    have ea : α^2 - (a+b+c)*α + a*c = 0 := by rw [← hs, ← hp]; ring
    have eb : β^2 - (a+b+c)*β + a*c = 0 := by rw [← hs, ← hp]; ring
    linear_combination (D/(α-β)*decay α t)*ea - (D/(α-β)*decay β t)*eb
  · convert (((decay_deriv β t).sub (decay_deriv α t)).const_mul (D/(α-β)*b)) using 1
    · rfl
    unfold central peripheral; ring

theorem central_concentration (D V α β c t : ℝ) :
    central D α β c t / V =
      D*(α-c)/(V*(α-β))*decay α t + D*(c-β)/(V*(α-β))*decay β t := by
  simp only [central, div_eq_mul_inv, _root_.mul_inv_rev]; ring

/-- Total loss is exactly the elimination from the central compartment. -/
theorem pool_balance {X Y : ℝ → ℝ} {a b c t : ℝ}
    (hx : HasDerivAt X (c*Y t - b*X t - a*X t) t)
    (hy : HasDerivAt Y (b*X t - c*Y t) t) :
    HasDerivAt (fun u => X u + Y u) (-a*X t) t := by
  convert hx.add hy using 1; ring

/- PKwR 8.11–8.12 and 8.19–8.21. -/
theorem two_pool_resolvent (s a b c : ℝ)
    (h : s^2 + (a+b+c)*s + a*c ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![s+a+b,-c; -b,s+c]
    M.det = s^2 + (a+b+c)*s + a*c ∧
    M⁻¹ = (1/(s^2+(a+b+c)*s+a*c)) • !![s+c,c; b,s+a+b] ∧
    M * M⁻¹ = 1 := by
  dsimp only
  have e : (s+a+b)*(s+c) - (-c)*(-b) = s^2+(a+b+c)*s+a*c := by ring
  have hd : (!![s+a+b,-c; -b,s+c] : Matrix (Fin 2) (Fin 2) ℝ).det =
      s^2+(a+b+c)*s+a*c := by rw [det_fin_two_of, e]
  refine ⟨hd, by rw [inv_two, e, neg_neg, neg_neg], mul_nonsing_inv _ ?_⟩
  rw [hd]; exact isUnit_iff_ne_zero.mpr h

def poolThree (s a b c d e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s+a+b+d,-c,-e; -b,s+c,0; -d,0,s+e]

theorem three_pool_polynomial (s a b c d e : ℝ) :
    (poolThree s a b c d e).det =
      s^3 + (a+b+c+d+e)*s^2 + (a*(c+e)+b*e+c*d+c*e)*s + a*c*e := by
  rw [poolThree, det_fin_three]
  simp; ring

theorem three_pool_adjugate (s a b c d e : ℝ) :
    let σ := s+a+b+d
    (poolThree s a b c d e).adjugate =
      !![(s+c)*(s+e),c*(s+e),e*(s+c);
         b*(s+e),σ*(s+e)-d*e,b*e;
         d*(s+c),d*c,σ*(s+c)-b*c] := by
  dsimp only [poolThree]
  rw [adjugate_fin_three_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/- PKwR 10.1, 10.2, 10.10 and 10.11. -/
theorem perfusion_solution {Q V K : ℝ} (hv : 0 < V) (hK : 0 < K)
    (A X t : ℝ) :
    let y := fun u => K*A+(X-K*A)*decay (Q/(V*K)) u
    y 0 = X ∧ HasDerivAt y (Q/V*(A-y t/K)) t := by
  dsimp only
  refine ⟨by simp [decay], ?_⟩
  convert (((decay_deriv (Q/(V*K)) t).const_mul (X-K*A)).const_add (K*A)) using 1
  field_simp; ring

theorem tissue_balance {X Y : ℝ → ℝ} {Q A K P V W t : ℝ} (hv : 0 < V) (hw : 0 < W)
    (hx : HasDerivAt X ((Q*(A-X t) - P*(X t - Y t/K))/V) t)
    (hy : HasDerivAt Y (P*(X t - Y t/K)/W) t) :
    HasDerivAt (fun u => V*X u + W*Y u) (Q*(A-X t)) t := by
  convert (hx.const_mul V).add (hy.const_mul W) using 1
  field_simp; ring

end Series
end
end
