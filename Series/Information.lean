module

public import Series.Counts

@[expose] public section
noncomputable section
namespace Series

open Matrix

open scoped Matrix MatrixOrder
variable {n p : Type*} [Fintype n]

/- PMx 22.2. W is the precision, u the mean derivative and A the
   symmetric covariance derivative for each parameter. -/
def informationMatrix (W : Matrix n n ℝ) (u : p → n → ℝ) (A : p → Matrix n n ℝ) :
    Matrix p p ℝ := Matrix.of fun k l =>
  u k ⬝ᵥ (W *ᵥ u l) + 1/2 * (W*A k*W*A l).trace

theorem precision_factor {W : Matrix n n ℝ} (hw : W.PosSemidef) :
    ∃ R : Matrix n n ℝ, W = Rᵀ*R := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hw.nonneg
  exact ⟨R,by simpa [star_eq_conjTranspose] using hR⟩

theorem trace_gram (R A B : Matrix n n ℝ) (ha : Aᵀ = A) :
    ((Rᵀ*R)*A*(Rᵀ*R)*B).trace =
    ∑ ij : n × n, (R*A*Rᵀ) ij.1 ij.2 * (R*B*Rᵀ) ij.1 ij.2 := by
  have h : ((Rᵀ*R)*A*(Rᵀ*R)*B).trace = ((R*A*Rᵀ)*(R*B*Rᵀ)ᵀ).trace := by
    have e : (R*A*Rᵀ)ᵀ = R*A*Rᵀ := by simp [transpose_mul,ha,Matrix.mul_assoc]
    conv_rhs => arg 1; lhs; rw [← e]
    rw [trace_transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm Rᵀ]
    simp only [Matrix.mul_assoc]
  rw [h,Fintype.sum_prod_type]
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply]

theorem information_gram (R : Matrix n n ℝ) (u : p → n → ℝ) (A : p → Matrix n n ℝ)
    (ha : ∀ k, (A k)ᵀ = A k) :
    let U : Matrix n p ℝ := Matrix.of fun i k => (R *ᵥ u k) i
    let D : Matrix (n × n) p ℝ := Matrix.of fun ij k => (R*A k*Rᵀ) ij.1 ij.2
    informationMatrix (Rᵀ*R) u A = Uᵀ*U + (1/2:ℝ) • (Dᵀ*D) := by
  intro U D
  ext k l
  rw [informationMatrix,Matrix.of_apply,trace_gram R _ _ (ha k),
    ← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rfl

theorem gram_psd (M : Matrix n p ℝ) : (Mᵀ*M).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self M

theorem information_psd {W : Matrix n n ℝ} (hw : W.PosSemidef)
    (u : p → n → ℝ) (A : p → Matrix n n ℝ) (ha : ∀ k, (A k)ᵀ = A k) :
    (informationMatrix W u A).PosSemidef := by
  obtain ⟨R,rfl⟩ := precision_factor hw
  rw [information_gram R u A ha]
  apply Matrix.PosSemidef.add
  · apply gram_psd
  · apply Matrix.PosSemidef.smul
    · apply gram_psd
    · norm_num

theorem design_psd {ι : Type*} [Fintype ι] (W : ι → Matrix n n ℝ)
    (u : ι → p → n → ℝ) (A : ι → p → Matrix n n ℝ)
    (hw : ∀ i, (W i).PosSemidef) (ha : ∀ i k, (A i k)ᵀ = A i k) :
    (∑ i, informationMatrix (W i) (u i) (A i)).PosSemidef :=
  posSemidef_sum _ (fun i _ => information_psd (hw i) (u i) (A i) (ha i))

end Series
end
end
