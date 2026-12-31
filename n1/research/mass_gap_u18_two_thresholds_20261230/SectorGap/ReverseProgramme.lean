import SectorGap.MixedProgramme
import SectorGap.ReverseSupply

/-!
# A lattice pair estimate before theory and stress reconstruction

The same symmetric representatives and ordered corrections are used.
For comparison the panel can also be extracted from any complete
set of the previous estimates.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag BoundsSplit FieldNodes Split NameList Construct
namespace SectorGap.SiteMean

variable {P : Programme} (X : Auxiliary P)

def FromPairs : Prop :=
  ∃ (R : Renormalization P.tr) (op : Selection P.R → Moves) (m : ℕ) (n : Names) (s t : ℂ) (V : Label),
    LiftSetup X R n V ∧ LiftTests X op m (chosen n V s t) ∧
    ReverseSupply.Before P op X (chosen n V s t) (grouped X) ∧
    (AxisTest.Signal (zeroRen X) (chosen n V s t) ∨
      (Probe.Paths (zeroRen X) (chosen n V s t) ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X))))

theorem pair_lattice {j l : ℕ} (lat : ExplicitLattice P.tr j l)
    {R : Renormalization P.tr} {op : Selection P.R → Moves} {m : ℕ} {n : Names}
    {s t : ℂ} {V : Label} (a : LiftSetup X R n V) (b : LiftTests X op m (chosen n V s t)) :
    Grid (base X m) ∧ WindowLattice P op (base X m) X (chosen n V s t) (grouped X) := by
  have g : Grid (base X m) := lat.grid ⟨m,rfl⟩
  have lt : GroupedTests X op m (chosen n V s t) :=
    ⟨lift_support X a,b.filled,b.reflection,b.many,b.rotation,b.flux,b.ward,b.pair,b.periodic,b.paired⟩
  have z := grouped_words X lat m (lift_setup X a) lt
  exact ⟨g,Suppliers.words g (same_words.mp z)⟩

theorem into_mixed {j l : ℕ} (ch : Energy.Choice P.tr) (lat : ExplicitLattice P.tr j l)
    (h : FromPairs X) : FromMixed X := by
  obtain ⟨R,op,m,n,s,t,V,a,b,c,d⟩ := h
  obtain ⟨grid,f⟩ := pair_lattice X lat a b
  exact ⟨R,op,m,n,s,t,V,a,b,ReverseSupply.restore ch grid f c,d⟩

theorem same_pairs {j l : ℕ} (ch : Energy.Choice P.tr) (lat : ExplicitLattice P.tr j l) :
    FromPairs X ↔ FromMixed X := by
  refine ⟨into_mixed X ch lat,?_⟩
  rintro ⟨R,op,m,n,s,t,V,a,b,c,d⟩
  obtain ⟨grid,f⟩ := pair_lattice X lat a b
  exact ⟨R,op,m,n,s,t,V,a,b,ReverseSupply.extract ch grid f c,d⟩

theorem from_pairs {j l : ℕ} (ch : Energy.Choice P.tr) (lat : ExplicitLattice P.tr j l)
    (h : FromPairs X) : MomentBlueprint X :=
  from_mixed X ch lat (into_mixed X ch lat h)

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.pair_lattice
#print axioms SectorGap.SiteMean.into_mixed
#print axioms SectorGap.SiteMean.same_pairs
#print axioms SectorGap.SiteMean.from_pairs
