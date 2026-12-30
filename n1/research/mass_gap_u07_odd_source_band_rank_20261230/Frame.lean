import PairObserver.Weights

/-! Real functional calculus in one orthonormal frame for both endpoint bounds. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (U : Matrix ι ι ℂ) (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
  {τ : ℝ} {f g : ι → ℝ}

def weight (f : ι → ℝ) := U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ

theorem weight_real (f : ι → ℝ) : (weight U f)ᴴ = weight U f := by
  have e : star (fun i => (f i : ℂ)) = (fun i => (f i : ℂ)) := by
    funext i
    simp
  simp [weight,conjTranspose_mul,Matrix.mul_assoc,e]

theorem weight_scale (t : ℝ) (f : ι → ℝ) :
    (t:ℂ) • weight U f = weight U (fun i => t * f i) := by
  unfold weight
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
  congr 2
  ext i j
  by_cases e : i = j <;> simp [Matrix.diagonal_apply,e]

theorem weight_sub (f g : ι → ℝ) :
    weight U f - weight U g = weight U (fun i => f i - g i) := by
  simp only [weight,← Matrix.sub_mul,← Matrix.mul_sub,Matrix.diagonal_sub,Complex.ofReal_sub]

theorem weight_pos (h : ∀ i, 0 ≤ f i) : PosSemidef (weight U f) := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨h i,rfl⟩

include hr in
theorem weight_one : weight U (fun _ => 1) = 1 := by
  simpa [weight,Matrix.diagonal_one] using hr

include hl in
theorem weight_mul (f g : ι → ℝ) :
    weight U f * weight U g = weight U (fun i => f i * g i) := by
  unfold weight
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hl,
    Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,Matrix.diagonal_mul_diagonal]
  simp

#print axioms ParityRank.weight
#print axioms ParityRank.weight_real
#print axioms ParityRank.weight_scale
#print axioms ParityRank.weight_sub
#print axioms ParityRank.weight_pos
#print axioms ParityRank.weight_one
#print axioms ParityRank.weight_mul

end ParityRank
end
