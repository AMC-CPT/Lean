module

public import Series.LinearAlgebra

@[expose] public section
noncomputable section
namespace Series

open Module LinearMap InnerProductSpace

open scoped RealInnerProductSpace

/-- SciCompR 10.11, compact SVD. The truncation has exactly rank(T) terms.
    The zero map has the empty expansion, and repeated singular values are permitted. -/
theorem compact_svd {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) {r : ℕ} (hr : finrank ℝ T.range = r) :
    ∃ (d : Fin r → ℝ) (u : Fin r → F) (v : Fin r → E),
      Antitone d ∧ (∀ i, 0 < d i) ∧ Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
      (∀ i, T (v i) = d i • u i) ∧
      ∀ x, T x = ∑ i, (d i * ⟪v i, x⟫) • u i := by
  subst r
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let j := Fin.castLE (T.finrank_range_le)
  let d (i : Fin (finrank ℝ T.range)) := T.singularValues i
  let v := b ∘ j
  let u (i : Fin (finrank ℝ T.range)) := (d i)⁻¹ • T (v i)
  have pos (i) : 0 < d i := T.singularValues_pos_iff_lt_finrank_range.mpr i.isLt
  have inj : Function.Injective j := Fin.castLE_injective _
  have dot (i k : Fin (finrank ℝ E)) :
      ⟪T (b i), T (b k)⟫ = T.singularValues i ^ 2 * (if i = k then 1 else 0) := by
    have he : T.adjoint (T (b i)) = (T.singularValues i ^ 2) • b i := by
      rw [T.sq_singularValues_fin rfl]
      simpa only [b, LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
    rw [← T.adjoint_inner_left, he, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
  have pair (i) : T (v i) = d i • u i := (smul_inv_smul₀ (pos i).ne' _).symm
  refine ⟨d,u,v,fun _ _ h => T.singularValues_antitone h, pos, ?_,
    b.orthonormal.comp j inj, pair, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i k
    simp only [u,v,Function.comp_apply,real_inner_smul_left,real_inner_smul_right,dot,
      inj.eq_iff]
    by_cases h : i = k
    · subst k
      change (d i)⁻¹ * ((d i)⁻¹ * (d i ^ 2 * _)) = _
      have hi := pos i
      simp only [ite_true]; field_simp
    · simp [h]
  · intro x
    have e := congrArg T (b.sum_repr x)
    rw [map_sum] at e
    simp only [map_smul, OrthonormalBasis.repr_apply_apply] at e
    refine e.symm.trans (Eq.symm (Fintype.sum_of_injective j inj _ _ ?_ ?_))
    · intro i hi
      have hn : finrank ℝ T.range ≤ i.val := by
        by_contra! hh
        exact hi ⟨⟨i.val,hh⟩,rfl⟩
      have hz : T (b i) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), dot, T.singularValues_eq_zero_iff_le_finrank_range.mpr hn]
        simp
      rw [hz,smul_zero]
    · intro i
      change (d i * ⟪v i,x⟫) • u i = ⟪v i,x⟫ • T (v i)
      rw [pair, mul_comm]
      exact (smul_smul _ _ _).symm

/-- Matrix version with column families and the entrywise outer-product sum. -/
theorem rectangular_svd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ∃ (d : Fin A.rank → ℝ) (u : Fin A.rank → EuclideanSpace ℝ m)
      (v : Fin A.rank → EuclideanSpace ℝ n),
      Antitone d ∧ (∀ i, 0 < d i) ∧ Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
      ∀ i j, A i j = ∑ k, d k * u k i * v k j := by
  classical
  have hr : finrank ℝ (Matrix.toEuclideanLin A).range = A.rank := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (A.rank_eq_finrank_range_toLin _ _).symm
  obtain ⟨d,u,v,hd,hp,hu,hv,_,he⟩ := compact_svd (Matrix.toEuclideanLin A) hr
  refine ⟨d,u,v,hd,hp,hu,hv,?_⟩
  intro i j
  have h := congrArg (EuclideanSpace.proj i) (he (EuclideanSpace.single j 1))
  simp [Matrix.toEuclideanLin, EuclideanSpace.inner_single_right] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Series
end
end
