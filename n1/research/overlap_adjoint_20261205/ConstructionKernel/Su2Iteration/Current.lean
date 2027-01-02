import Su2Iteration.Response
import Su2Iteration.Microscopic
import Su2Iteration.Mixed

/-! Weak form of the transported current. Every coarse test is allowed, the contact is the actual inverse-charge contact, and the unfactored overlap remainder is explicit. -/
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

open CliffordAlgebra

variable (r : FixedRegulator) (j : ℕ) (U : Config (period r j))

theorem dilation_chir :
    dilation r j U * chir (n:=period r j) = chir (n:=r.geometry.n) * dilation r j U := by
  rw [dilation_scale,Matrix.smul_mul,Matrix.mul_smul,hierarchical_chir]

theorem current_identity (u : Test r.slots) (p : Bra r.slots) :
    gen (u ᵥ* (dilation r j U * axialQ U)) * chain r j U p =
      chain r j U (gen (u ᵥ* chir) * p) -
        (covariance j:ℂ) • chain r j U (contractLeft (contactForm r.geometry.n (u ᵥ* chir)) p) -
        gen (u ᵥ* (chir * dilation r j U * overlap U)) * chain r j U p := by
  simp only [chain_pull]
  rw [pull_rule,add_sub_cancel_right,axialQ,← Matrix.mul_assoc,dilation_chir,Matrix.mul_sub,
    Matrix.mul_one,Matrix.vecMul_sub,Matrix.vecMul_vecMul,gen,map_sub,sub_mul]
  rfl

theorem chain_variation (p : Bra r.slots) :
    variation (axialQ U) (chain r j U p) =
      ∑ i, gen ((dilation r j U * axialQ U) i) * chain r j U (contractLeft (coordinate i) p) := by
  simp only [chain_pull,variation_pull,response]

theorem transmitted_variation (A : Marks r) (p : Bra r.slots) (V : Config (period r (j+1))) :
    variation (axialQ V) (transmit A (j+1) V p) =
      response (mean (n:=period r j) V) (1/3) (mean (n:=period r j) V * axialQ (n:=period r j * 3) V)
        (transmit A j (path (n:=period r j) V) p) * A.test (j+1) V +
      pull (mean (n:=period r j) V) (1/3) (transmit A j (path (n:=period r j) V) p) *
        variation (axialQ V) (A.test (j+1) V) := by
  rw [transmit,variation_product,variation_pull]

end XuGap.Su2Construction.Block
end
