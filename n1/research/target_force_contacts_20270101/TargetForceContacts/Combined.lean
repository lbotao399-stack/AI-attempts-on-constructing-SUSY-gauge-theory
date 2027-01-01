import TargetForceContacts.Zero

/-! The two-link force at x and its exact difference from the raw two-slot deletion. -/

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
variable (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (r : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def forceSite (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  centeredForce x μ a (x,r,a) y ρ σ t w U + ∑ b, turnColor x μ a b U •
    centeredForce (x - unitStep μ) μ b (x,r,a) y ρ σ t w U

def diffSite (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  delta x μ a (x,r,a) y ρ σ t w U + ∑ b, turnColor x μ a b U •
    delta (x - unitStep μ) μ b (x,r,a) y ρ σ t w U

theorem diffSite_eq (w : Weight N) :
    diffSite x μ a r y ρ σ t w =
      fun U => forceSite x μ a r y ρ σ t w U - both x μ a r y ρ σ t U := by
  funext U
  simp only [diffSite, delta, smul_sub, Finset.sum_sub_distrib, forceSite, both, previous]
  abel

theorem difference_zero (β : ℝ) (hc : IsCutoff c)
    (hx : x ≠ y) (hp : x - unitStep μ ≠ y) :
    zeroMean (law β c (diffSite x μ a r y ρ σ t (wilsonFamily N β hc))) := by
  have h := forward x μ a (x,r,a) y ρ σ t β hc hx hx
  have b := zeroMean.sum fun i => backward μ a (x,r,a) y ρ σ t x i β hc hx hp
  convert h.add b using 1
  funext U
  unfold diffSite
  rw [law_add, law_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => law_smul _ _ _ _ _

end
end TargetForceContacts

#print axioms TargetForceContacts.forceSite
#print axioms TargetForceContacts.diffSite
#print axioms TargetForceContacts.diffSite_eq
#print axioms TargetForceContacts.difference_zero
