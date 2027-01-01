import SectorGap.MixedConditions
import SectorGap.JetMagnetic

/-!
# The selected lattice with the square supplied by the mixed relations

The chosen large and magnetic boxes are unchanged. The equivalence
is asserted for an explicit trajectory with the energy selection.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag BoundsSplit FieldNodes Split NameList Construct
namespace SectorGap.SiteMean

variable {P : Programme} (X : Auxiliary P)

def FromMixed : Prop :=
  ∃ (R : Renormalization P.tr) (op : Selection P.R → Moves) (m : ℕ) (n : Names) (s t : ℂ) (V : Label),
    LiftSetup X R n V ∧ LiftTests X op m (chosen n V s t) ∧
    MixedSupply.Before P op X (chosen n V s t) (grouped X) ∧
    (AxisTest.Signal (zeroRen X) (chosen n V s t) ∨
      (Probe.Paths (zeroRen X) (chosen n V s t) ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X))))

theorem same_mixed {j l : ℕ} (ch : Energy.Choice P.tr) (lat : ExplicitLattice P.tr j l) :
    FromMixed X ↔ Lifted X := by
  constructor
  · rintro ⟨R,op,m,n,s,t,V,a,b,c,d⟩
    have g : Grid (base X m) := lat.grid ⟨m,rfl⟩
    have lt : GroupedTests X op m (chosen n V s t) :=
      ⟨lift_support X a,b.filled,b.reflection,b.many,b.rotation,b.flux,b.ward,b.pair,b.periodic,b.paired⟩
    have z := grouped_words X lat m (lift_setup X a) lt
    have full := MixedSupply.restore ch g (Suppliers.words g (same_words.mp z)) c
    exact ⟨R,op,m,n,s,t,V,a,b,full,d⟩
  · rintro ⟨R,op,m,n,s,t,V,a,b,c,d⟩
    exact ⟨R,op,m,n,s,t,V,a,b,MixedSupply.forget c,d⟩

theorem from_mixed {j l : ℕ} (ch : Energy.Choice P.tr) (lat : ExplicitLattice P.tr j l)
    (h : FromMixed X) : MomentBlueprint X :=
  of_lift X lat ((same_mixed X ch lat).mp h)

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.same_mixed
#print axioms SectorGap.SiteMean.from_mixed
