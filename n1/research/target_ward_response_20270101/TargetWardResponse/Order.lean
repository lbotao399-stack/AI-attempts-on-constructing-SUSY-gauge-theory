import TargetWardResponse.Shift

/-! Place the single strength spectator on the right. Its original position in the native variation identity is on the left. -/

namespace TargetWardResponse
open YM.CF Paper Filter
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
open TargetOverlapRow
open TargetForceContacts
variable (x : Paper.Lattice N) (α : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

theorem interchange (i : Component N) (U : GaugeField (N*2)) :
    latticeField y U (.strength ρ σ t) * gluino i = -spectator i y ρ σ t U := by
  rw [spectator, ← actual, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a : gluino j * gluino i = -(gluino i * gluino j) := gen_swap j i
  rw [smul_mul_assoc, mul_smul_comm, a, smul_neg]

theorem reorder_turn (w : Weight N) (μ : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) :
    -(latticeField y U (.strength ρ σ t) *
      (linkForce (opposite N) w x μ a U * turnField x α μ a)) =
      ∑ s, gamma μ α s •
        (spectator (x,s,a) y ρ σ t U * linkForce (opposite N) w x μ a U) := by
  rw [force_commute, ← mul_assoc, turnField, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, interchange, neg_mul, smul_neg, neg_neg]

theorem reorder_slope (M : FieldOp N) (h : Mᵀ = -M) (i : Component N) (U : GaugeField (N*2)) :
    latticeField y U (.strength ρ σ t) * slopeForm M i =
      ∑ j, M i j • spectator j y ρ σ t U := by
  rw [slopeForm, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have q : M j i = -M i j := congrFun (congrFun h i) j
  rw [q, mul_smul_comm]
  change (1/2:ℂ) • ((-M i j - M i j) •
    (latticeField y U (.strength ρ σ t) * gluino j)) = _
  rw [interchange]
  module

end
end TargetWardResponse

#print axioms TargetWardResponse.interchange
#print axioms TargetWardResponse.reorder_turn
#print axioms TargetWardResponse.reorder_slope
