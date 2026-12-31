import LatticeCharacter.Descend
import LatticeCharacter.Reflection
import LatticeDag.Split.Descend

/-! The rotation clause follows from separated vacuum words and the adjoint character on the prescribed Euclidean operations. -/

noncomputable section

open Filter Topology Set Function
open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit LatticeDag
namespace LatticeCharacter

variable {P : Programme} {E : Euclid P}

theorem rotation (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) {X : Xi.Auxiliary P} (zero : MassZero X)
    {q : Module.End ℂ Label} (order : ∀ V, q (q (q (q V))) = V)
    (wi : Invariant X q) (s : Selection P.R)
    (starred : ∀ V, q ((E.o s).star V) = (E.o s).star (q V))
    (g : SL2 × SL2) (V : Label) :
    (P.limit s).read (q ((E.o s).rot g V)) = (P.limit s).read ((E.o s).rot g (q V)) := by
  obtain ⟨ch,onto,p,hc⟩ := descended l c chosen words zero order wi s
  have B := built l c chosen s
  have adj (W : (P.limit s).T.L) : ch ((P.limit s).T.star W) = (P.limit s).T.star (ch W) := by
    obtain ⟨W,rfl⟩ := B.onto W
    rw [B.star,← hc,← hc,B.star,starred]
  have inj := injective_of_built (l.points s) B
  rw [hc,← B.rot,← B.rot,hc]
  exact internal B.spaces B.rotations B.fields B.relativity inj adj p onto g _

theorem quarter_rotation (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) {X : Xi.Auxiliary P} (zero : MassZero X)
    (wi : Invariant X lQuarter) (s : Selection P.R) (e : (E.o s).star = NameList.ρ)
    (g : SL2 × SL2) (V : Label) :
    (P.limit s).read (lQuarter ((E.o s).rot g V)) =
      (P.limit s).read ((E.o s).rot g (lQuarter V)) :=
  rotation l c chosen words zero lQuarter_four wi s
    (fun W => by rw [e]; exact reflection _ W) g V

end LatticeCharacter

#print axioms LatticeCharacter.rotation
#print axioms LatticeCharacter.quarter_rotation
