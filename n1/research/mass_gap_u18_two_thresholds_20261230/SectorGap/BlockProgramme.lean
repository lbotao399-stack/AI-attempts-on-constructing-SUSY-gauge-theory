import SectorGap.BlockBridge
import SectorGap.MeanWords

/-!
# An all-weight ordered prescription

The support test concerns only the ordinary map. The corrected
ordered coefficients, including all internal contractions, are
determined before the other large-torus estimates are imposed.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag BoundsSplit FieldNodes Split NameList Construct
namespace SectorGap.SiteMean
variable {P : Programme} (X : Auxiliary P)

def grouped : Ordered.Fields P :=
  let A := LocalOrder.Wick.transform X.R0
  let z := Ordered.meanO (Ordered.atZero A)
  ⟨A,z,A,z⟩

theorem grouped_prescription (hm : P.tr.Massless) (m : ℕ) :
    LatticeOpen.Massless P (base X m) (grouped X) :=
  ⟨hm,ren X hm,rfl,rfl⟩

theorem grouped_contact (m : ℕ)
    (h : LocalOrder.Wick.Support (zeroRen X) OneMap.homogeneous) :
    Ordered.ContactIsLower (tr := massless P.tr) (base X m).G (base X m).R (base X m).z
      (Ordered.atZero (grouped X).R0) (grouped X).z0 :=
  LocalOrder.Wick.bridge (zeroRen X) OneMap.homogeneous h

structure GroupedTests (op : Selection P.R → Moves) (m : ℕ) (n : Names) : Prop where
  support : LocalOrder.Wick.Support (zeroRen X) OneMap.homogeneous
  filled : Ordered.FilledCellsO ((grouped X).notes (base X m))
  reflection : Ordered.ReflectionPositiveO ((grouped X).notes (base X m))
  many : Ordered.ManyFieldsO ((grouped X).notes (base X m))
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P (grouped X).R (opsOf op)
  flux : Energy.FluxFormulaHalf (base X m) n
  ward : Ordered.WardBesideHalf P (grouped X).R n
  pair : MomentTest.Single X 1
  periodic : PeriodBaire.Moments X
  paired : Fit.Paired X

theorem grouped_words {j l : ℕ} (lat : ExplicitLattice P.tr j l) (m : ℕ)
    {n : Names} {V : Label} {op : Selection P.R → Moves} {s t : ℂ}
    (h : Setup X n V) (u : GroupedTests X op m (chosen n V s t)) :
    MomentWords P op (base X m) X (chosen n V s t) (grouped X) := by
  obtain ⟨a,k,_⟩ := conventions X lat m (s := s) (t := t) h
  exact ⟨a,k,Or.inr ⟨grouped_prescription X h.mass m,grouped_contact X m u.support⟩,
    u.filled,u.reflection,u.many,u.rotation,u.flux,u.ward,u.pair,u.periodic,u.paired⟩

def Grouped : Prop :=
  ∃ (op : Selection P.R → Moves) (m : ℕ) (n : Names) (s t : ℂ) (V : Label),
    Setup X n V ∧ GroupedTests X op m (chosen n V s t) ∧
    Remaining P op X (chosen n V s t) (grouped X) ∧
    (AxisTest.Signal (zeroRen X) (chosen n V s t) ∨
      (Probe.Paths (zeroRen X) (chosen n V s t) ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X))))

theorem of_grouped {j l : ℕ} (lat : ExplicitLattice P.tr j l) (h : Grouped X) :
    MomentBlueprint X := by
  obtain ⟨op,m,n,s,t,V,a,b,c,d⟩ := h
  exact ⟨op,base X m,chosen n V s t,grouped X,⟨m,rfl⟩,grouped_words X lat m a b,c,d⟩

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.grouped_prescription
#print axioms SectorGap.SiteMean.grouped_contact
#print axioms SectorGap.SiteMean.grouped_words
#print axioms SectorGap.SiteMean.of_grouped
