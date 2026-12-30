import MassLift.Matched
import LatticeDag.Names

/-! Apply the two comparison results to the chosen maps and names. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
variable {E : FieldNodes.Euclid P}

theorem align (choice : OneMap.Renorm X D)
    (h : MassComparison P.R (tiedScalar P.R D) D) : Aligned X D :=
  ⟨choice.atZero.symm, choice.conventions.span, choice.shift.centred, h⟩


theorem massZero (choice : OneMap.Renorm X D)
    (h : MassComparison P.R (tiedScalar P.R D) D) (fr : FieldNodes.FreeLimit P E)
    (same : SameTop X) : MassZero X :=
  (align choice h).matched (same_meeting fr choice.plus same)

def withPlus (n : FieldNodes.Names) : FieldNodes.Names :=
  { n with φ := plusName.val }

/-- Normalization one, before changing any of the other names. -/
theorem named_field {n : FieldNodes.Names} (h : FieldNodes.Named P (withPlus n))
    (s : Selection P.R) {V : Label} (hv : V.val = classicalZero.mkQ plusRaw) :
    (P.limit s).read V = (P.limit s).T.φ := by
  rw [show V = plusName.val from Subtype.ext hv]
  exact (h s).φ

theorem phi_is_plus {n : FieldNodes.Names} (h : FieldNodes.Named P (withPlus n)) :
    LatticeDag.Xi.PhiIsPlus P := by
  intro s _ V hV
  exact ⟨1,one_ne_zero,by rw [one_smul]; exact named_field h s hV⟩

#print axioms MassLift.align
#print axioms MassLift.massZero
#print axioms MassLift.withPlus
#print axioms MassLift.named_field
#print axioms MassLift.phi_is_plus

end MassLift
end
