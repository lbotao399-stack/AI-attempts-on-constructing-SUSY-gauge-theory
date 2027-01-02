import Su2Iteration.Split

/-! The centered two-row contact between any two retained scales in both orders. Independent later noise does not contract with an earlier field. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem covariance_add (j i : ℕ) :
    covariance (j+i) = covariance j + covariance i * ((3:ℝ)^j)⁻¹ := by
  rw [covariance,covariance,covariance,pow_add,mul_inv]
  ring

variable (r : FixedRegulator) (j i : ℕ) (U : Config (period (refined r j) i))

theorem split_kernel (p : Bra r.slots) :
    chain (refined r j) i U (chain r j (coarsen (refined r j) i U) p) =
      pull (dilation r j (coarsen (refined r j) i U) * dilation (refined r j) i U)
        (covariance (j+i)) p := by
  rw [chain_pull,chain_pull,compose_pull _ _ (dilation_charge _ _ _),covariance_add]
  push_cast
  rfl

theorem cross_projection :
    hierarchical (refined r j) i U *
      (hierarchical r j (coarsen (refined r j) i U) * hierarchical (refined r j) i U)ᴴ =
        (hierarchical r j (coarsen (refined r j) i U))ᵀ := by
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,hierarchical_orthogonal,Matrix.one_mul,
    hierarchical_real]

variable (u : Test (refined r j).slots) (v : Test r.slots)

def crossContact : ℂ :=
  -((covariance i:ℂ) * (((Real.sqrt 3:ℝ):ℂ)^j)⁻¹) *
    ((u ᵥ* ((charge (n:=period r j))⁻¹ * (hierarchical (refined r j) i U *
      (hierarchical r j (coarsen (refined r j) i U) * hierarchical (refined r j) i U)ᴴ))) ⬝ᵥ v)

theorem mixed_scalar :
    (covariance i:ℂ) *
      contactForm (period r j) u (v ᵥ* dilation r j (coarsen (refined r j) i U)) =
      crossContact r j i U u v := by
  rw [crossContact,cross_projection,dilation_scale,contact_read,vec_scale,dotProduct_smul,
    ← Matrix.mulVec_transpose (hierarchical r j _) v,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
    Matrix.neg_mul,Matrix.vecMul_neg,neg_dotProduct,smul_eq_mul]
  ring

theorem mixed_pair :
    chain (refined r j) i U (gen u * chain r j (coarsen (refined r j) i U) (gen v)) =
      gen (u ᵥ* dilation (refined r j) i U) *
        gen (v ᵥ* (dilation r j (coarsen (refined r j) i U) * dilation (refined r j) i U)) +
      crossContact r j i U u v • (1 : Bra (Slot (period (refined r j) i))) := by
  rw [chain_pull,chain_pull,pull_letter,pull_pair,mixed_scalar r j i U u v,Matrix.vecMul_vecMul]

theorem mixed_reverse :
    chain (refined r j) i U (chain r j (coarsen (refined r j) i U) (gen v) * gen u) =
      gen (v ᵥ* (dilation r j (coarsen (refined r j) i U) * dilation (refined r j) i U)) *
        gen (u ᵥ* dilation (refined r j) i U) -
      crossContact r j i U u v • (1 : Bra (Slot (period (refined r j) i))) := by
  rw [chain_pull,chain_pull,pull_letter,pull_pair,contact_flip u,mul_neg,
    mixed_scalar r j i U u v,Matrix.vecMul_vecMul,neg_smul,sub_eq_add_neg]

end XuGap.Su2Construction.Block
end
