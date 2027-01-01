import TargetWardResponse.Order

/-! The observed response with the very order and the Wilson family of Paper.variation_identity. -/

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

def observed (β : ℝ) (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  latticeField y U (.strength ρ σ t) * response (opposite N) w β x α U

def forceRaw (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ μ, ∑ a, ∑ s, gamma μ α s •
    (spectator (x,s,a) y ρ σ t U * linkForce (opposite N) w x μ a U)

def shiftRaw (β : ℝ) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ s, ∑ a, gluinoShift β x α s a U •
    (latticeField y U (.strength ρ σ t) *
      slopeForm (pairForm (opposite N) U) (x,s,a))

theorem original_order (β : ℝ) (w : Weight N) (U : GaugeField (N*2)) :
    observed x α y ρ σ t β w U =
      forceRaw x α y ρ σ t w U - shiftRaw x α y ρ σ t β U := by
  unfold observed response forceRaw shiftRaw
  rw [mul_neg, mul_add, neg_add, sub_eq_add_neg]
  congr 1
  · simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, reorder_turn]
  simp only [Finset.mul_sum, mul_smul_comm]

theorem raw_vanishes (β : ℝ) (hc : IsCutoff c) (h : x ≠ y) :
    zeroMean (law β c (observed x α y ρ σ t β (wilsonFamily N β hc))) := by
  have v := variation_identity (opposite N) (wilsonFamily N β hc) (wilson_smooth β hc)
    (field_smooth y ρ σ t) shift_smooth β x α
  have z := v.2.2
  have a : variation β x α (fun U => latticeField y U (.strength ρ σ t)) =
      fun _ => 0 := funext (variation_far h β α _)
  rw [a] at z
  simp only [integrand, mul_zero, map_zero, integral_zero] at z
  refine ⟨v.2.1.div_const _, ?_⟩
  rw [reading_law, expectation]
  exact div_eq_zero_iff.mpr (.inl z.symm)

end
end TargetWardResponse

#print axioms TargetWardResponse.observed
#print axioms TargetWardResponse.forceRaw
#print axioms TargetWardResponse.shiftRaw
#print axioms TargetWardResponse.original_order
#print axioms TargetWardResponse.raw_vanishes
