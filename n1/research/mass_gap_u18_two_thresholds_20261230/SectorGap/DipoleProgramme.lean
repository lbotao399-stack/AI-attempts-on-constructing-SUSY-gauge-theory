import SectorGap.MixedProgramme
import SectorGap.DipoleSupply

/-!
# One finite panel before the choice of functions and theory

The same symmetric representatives and ordered corrections are used.
For comparison the panel can also be extracted from any complete
set of the previous estimates.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag BoundsSplit FieldNodes Split NameList Construct
namespace SectorGap.SiteMean

variable {P : Programme} (X : Auxiliary P)

def Dipoles : Prop :=
  ∃ (R : Renormalization P.tr) (op : Selection P.R → Moves) (m : ℕ) (n : Names) (s t : ℂ) (V : Label),
    LiftSetup X R n V ∧ LiftTests X op m (chosen n V s t) ∧
    DipoleSupply.Before P op X (chosen n V s t) (grouped X) ∧
    (AxisTest.Signal (zeroRen X) (chosen n V s t) ∨
      (Probe.Paths (zeroRen X) (chosen n V s t) ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X))))

theorem same_dipoles {j l : ℕ} (ch : Energy.Choice P.tr) (lat : ExplicitLattice P.tr j l) :
    Dipoles X ↔ FromMixed X := by
  have key (R : Renormalization P.tr) (op : Selection P.R → Moves) (m : ℕ) (n : Names)
      (s t : ℂ) (V : Label) (a : LiftSetup X R n V) (b : LiftTests X op m (chosen n V s t)) :
      DipoleSupply.Before P op X (chosen n V s t) (grouped X) ↔
        MixedSupply.Before P op X (chosen n V s t) (grouped X) := by
    have g : Grid (base X m) := lat.grid ⟨m,rfl⟩
    have lt : GroupedTests X op m (chosen n V s t) :=
      ⟨lift_support X a,b.filled,b.reflection,b.many,b.rotation,b.flux,b.ward,b.pair,b.periodic,b.paired⟩
    have z := grouped_words X lat m (lift_setup X a) lt
    exact DipoleSupply.same ch g (Suppliers.words g (same_words.mp z))
  constructor
  · rintro ⟨R,op,m,n,s,t,V,a,b,c,d⟩
    exact ⟨R,op,m,n,s,t,V,a,b,(key R op m n s t V a b).mp c,d⟩
  · rintro ⟨R,op,m,n,s,t,V,a,b,c,d⟩
    exact ⟨R,op,m,n,s,t,V,a,b,(key R op m n s t V a b).mpr c,d⟩

theorem from_dipoles {j l : ℕ} (ch : Energy.Choice P.tr) (lat : ExplicitLattice P.tr j l)
    (h : Dipoles X) : MomentBlueprint X :=
  from_mixed X ch lat ((same_dipoles X ch lat).mp h)

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.same_dipoles
#print axioms SectorGap.SiteMean.from_dipoles
