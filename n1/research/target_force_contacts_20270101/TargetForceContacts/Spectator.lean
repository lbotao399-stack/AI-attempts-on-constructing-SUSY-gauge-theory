import TargetForceContacts.Force

/-! One strength insertion with all three colors and the actual differentiated Wilson density. -/

namespace TargetForceContacts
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
variable (z : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def spectator (U : GaugeField (N*2)) : Grassmann N :=
  gluino i * latticeField y U (.strength ρ σ t)

def centeredForce (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ l, letter y ρ σ t U l •
    responseSlot (overlapSlope (opposite N) (fermionLinks U) (z,μ) a)
      (logSlope w (fineSite z,μ) a U) i l

theorem apart (h : i.1 ≠ y) (U : GaugeField (N*2)) :
    (∑ l, letter y ρ σ t U l • wick i l) = spectator i y ρ σ t U := by
  rw [spectator, ← actual, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm]
  by_cases g : l.1 = y
  · have d : i.1 ≠ l.1 := g.symm ▸ h
    simp only [wick, onSpin, of_apply, if_neg d, zero_smul, sub_zero]
  · simp [letter, g]

theorem split_force (β : ℝ) (hc : IsCutoff c) (hi : i.1 ≠ y)
    (U : GaugeField (N*2)) (hw : wilsonWeight β c U ≠ 0) :
    centeredForce z μ a i y ρ σ t (wilsonFamily N β hc) U =
      spectator i y ρ σ t U * linkForce (opposite N) (wilsonFamily N β hc) z μ a U +
      signedPair (z,μ) a i y ρ σ t U := by
  rw [centeredForce, ← apart i y ρ σ t hi, combine (z,μ) a i y ρ σ t β hc U hw]
  simp only [resolve _ (varied_skew (z,μ) a β hc U hw), smul_add, Finset.sum_add_distrib,
    Finset.sum_mul, smul_mul_assoc, linkForce, pairSlope]
  congr 1
  simp only [follow, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

end
end TargetForceContacts

#print axioms TargetForceContacts.spectator
#print axioms TargetForceContacts.centeredForce
#print axioms TargetForceContacts.apart
#print axioms TargetForceContacts.split_force
