import MassLift.Remaining

/-! Apply the reduction to the exact lattice statement. This theorem is conditional. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open LatticeDag.BoundsSplit
variable {P : Programme} {E : FieldNodes.Euclid P} {X : Auxiliary P} {D : Notes P.tr}

/-- A named type for independent kernel replay. The name of the plus
bilinear is fixed in Named. BoxFlux uses only J and Jb. -/
def Claim : Prop :=
  ∀ (P : Programme) (E : FieldNodes.Euclid P) (D : Notes P.tr),
    BoundsLeaves P.R D →
    FieldNodes.LatticeLeaves P E D → FieldNodes.AdjointIsReflection E D →
    FieldNodes.ClosedLeaves → FieldNodes.FreeLimit P E → FromWeightEight P E →
    VacuaLeaves → LatticeDag.Xi.ConstantPair → LatticeDag.Xi.LocalWard →
    LatticeDag.Xi.TorusSum → LatticeDag.Xi.ShellLimit →
    FieldNodes.Chosen P E → FieldNodes.SectorFreeLimit P →
    Energy.Choice P.tr → ∀ n : FieldNodes.Names, FieldNodes.Named P (withPlus n) →
    Energy.BoxFlux P n → Energy.OddCurrents P → Energy.FluxAtRealTime →
    ChargeLeaves P → RingLeaves P → ∀ X : Auxiliary P, Remaining P E X →
    OneMap.Renorm X D → Sampled X → LatticeGap.Final

theorem reduced : Claim := by
  intro P E D h l adj cl fr a v constant ward torus shell chosen sectors choice n names
    box odd real c r X x renorm sample
  have b := bounds h renorm
  have fields := l.facts b renorm.shift.translation adj
  exact final_of_leaves P E D h l adj cl fr (equations a) v constant ward torus shell chosen
    sectors choice (withPlus n) names box odd real c r X
    (recover_leaves h renorm fields cl fr chosen names x sample) renorm

/-- An alternative with only a tail condition on local coefficients
in dimension three, in place of any test of the bare insertion. -/
def ViaSlots : Prop :=
  ∀ (P : Programme) (E : FieldNodes.Euclid P) (D : Notes P.tr),
    BoundsLeaves P.R D →
    FieldNodes.LatticeLeaves P E D → FieldNodes.AdjointIsReflection E D →
    FieldNodes.ClosedLeaves → FieldNodes.FreeLimit P E → FromWeightEight P E →
    VacuaLeaves → LatticeDag.Xi.ConstantPair → LatticeDag.Xi.LocalWard →
    LatticeDag.Xi.TorusSum → LatticeDag.Xi.ShellLimit →
    FieldNodes.Chosen P E → FieldNodes.SectorFreeLimit P →
    Energy.Choice P.tr → ∀ n : FieldNodes.Names, FieldNodes.Named P (withPlus n) →
    Energy.BoxFlux P n → Energy.OddCurrents P → Energy.FluxAtRealTime →
    ChargeLeaves P → RingLeaves P → ∀ X : Auxiliary P, Remaining P E X →
    OneMap.Renorm X D → (∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
      P.R.ren i N V.val [] - ((1 - P.tr.m i N)⁻¹ : ℝ) •
        X.R0.ren i N V.val [] ∈ polyDim 5) → LatticeGap.Final

theorem reduced_slots : ViaSlots := by
  intro P E D h l adj cl fr a v constant ward torus shell chosen sectors choice n names
    box odd real c r X x renorm k
  exact reduced P E D h l adj cl fr a v constant ward torus shell chosen sectors choice n names
    box odd real c r X x renorm (sample_of_slots fr h renorm k)

#print axioms MassLift.Claim
#print axioms MassLift.reduced
#print axioms MassLift.ViaSlots
#print axioms MassLift.reduced_slots

end MassLift
end
