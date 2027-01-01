import TargetDistinctPairContacts.Compare

/-! At the original scale the deficit is additive in the row cost. There is no additional volume term. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
variable (β : ℝ) (hc : IsCutoff c)
variable {a d h : ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem scalar {Q q b S C : ℝ}
    (u : 0 ≤ q) (v : 0 ≤ S) (k : 0 ≤ C) (o : b ≤ S * C / 2)
    (g : Q - q ≤ 1/8 * S^2 * C) :
    √(1+2*Q) + b ≤ √(1+2*q) + ((√C+C)/2) * S := by
  have p : √(1+2*Q) ≤ √(1+2*q) + S * √C / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (by positivity : 0 ≤ 1+2*q),div_pow,mul_pow,Real.sq_sqrt k]
    linarith [show 0 ≤ 2 * √(1+2*q) * (S * √C / 2) by positivity]
  linarith

def localPrice (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (d h : ℝ) :=
  √(1+2*localQ N a β hc d h)

theorem price_lower (N : ℕ+) (a d h : ℝ) :
    localPrice N a β hc d h ≤ rowPrice N β c := by
  have e := le_second β hc N a d h
  refine (Real.sqrt_le_sqrt (show 1+2*localQ N a β hc d h ≤
    1+2*‖actualCenterSecond N β c‖ by linarith)).trans ?_
  exact le_add_of_nonneg_right (norm_nonneg (oddMass N β c))

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.scalar
#print axioms TargetDistinctPairContacts.localPrice
#print axioms TargetDistinctPairContacts.price_lower
