import SectorGap.MeanWords
import SectorGap.QuarticBridge
import SectorGap.SingletBoundary

/-!
# Using the quartic correction on the selected torus

Only the ordered map changes. Its two entries coincide, with their
own means. The ordinary fields, the physical programme, the auxiliary
positive pair and the named plus bilinear are unchanged.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag BoundsSplit FieldNodes Split NameList Construct
namespace SectorGap.SiteMean
variable {P : Programme} (X : Auxiliary P)

def repaired : Ordered.Fields P :=
  let A := LocalOrder.Quartic.transform X.R0 1
  let z := Ordered.meanO (Ordered.atZero A)
  ⟨A,z,A,z⟩

theorem repaired_prescription (hm : P.tr.Massless) (m : ℕ) :
    LatticeOpen.Massless P (base X m) (repaired X) :=
  ⟨hm,ren X hm,rfl,rfl⟩

theorem repaired_iff (m : ℕ) :
    Ordered.ContactIsLower (tr := massless P.tr) (base X m).G (base X m).R (base X m).z
      (Ordered.atZero (repaired X).R0) (repaired X).z0 ↔
      LocalOrder.Quartic.Residual (zeroRen X) OneMap.homogeneous :=
  LocalOrder.Quartic.residual_iff (zeroRen X) OneMap.homogeneous

theorem repaired_low (i N : ℕ) {V : Label} (h : V ∈ Label.dim 11) :
    (repaired X).R.ren i N V = X.R0.ren i N V :=
  LocalOrder.Quartic.unchanged_label X.R0 1 i N h

/-- One corrected prescription for the large torus. -/
structure CorrectedTests (op : Selection P.R → Moves) (m : ℕ) (n : Names) : Prop where
  high : LocalOrder.Quartic.Residual (zeroRen X) OneMap.homogeneous
  filled : Ordered.FilledCellsO ((repaired X).notes (base X m))
  reflection : Ordered.ReflectionPositiveO ((repaired X).notes (base X m))
  many : Ordered.ManyFieldsO ((repaired X).notes (base X m))
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P (repaired X).R (opsOf op)
  flux : Energy.FluxFormulaHalf (base X m) n
  ward : Ordered.WardBesideHalf P (repaired X).R n
  pair : MomentTest.Single X 1
  periodic : PeriodBaire.Moments X
  paired : Fit.Paired X

theorem corrected_words {j l : ℕ} (lat : ExplicitLattice P.tr j l) (m : ℕ)
    {n : Names} {V : Label} {op : Selection P.R → Moves} {s t : ℂ}
    (h : Setup X n V) (u : CorrectedTests X op m (chosen n V s t)) :
    MomentWords P op (base X m) X (chosen n V s t) (repaired X) := by
  obtain ⟨a,k,_⟩ := conventions X lat m (s := s) (t := t) h
  exact ⟨a,k,Or.inr ⟨repaired_prescription X h.mass m,(repaired_iff X m).mpr u.high⟩,
    u.filled,u.reflection,u.many,u.rotation,u.flux,u.ward,u.pair,u.periodic,u.paired⟩

/-- The ordinary prescription still supplies the small-torus measurements
and the independent axis or point test. -/
def Corrected : Prop :=
  ∃ (op : Selection P.R → Moves) (m : ℕ) (n : Names) (s t : ℂ) (V : Label),
    Setup X n V ∧ CorrectedTests X op m (chosen n V s t) ∧
    Remaining P op X (chosen n V s t) (repaired X) ∧
    (AxisTest.Signal (zeroRen X) (chosen n V s t) ∨
      (Probe.Paths (zeroRen X) (chosen n V s t) ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X))))

theorem corrected {j l : ℕ} (lat : ExplicitLattice P.tr j l) (h : Corrected X) :
    MomentBlueprint X := by
  obtain ⟨op,m,n,s,t,V,a,b,c,d⟩ := h
  exact ⟨op,base X m,chosen n V s t,repaired X,⟨m,rfl⟩,corrected_words X lat m a b,c,d⟩

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.repaired_prescription
#print axioms SectorGap.SiteMean.repaired_iff
#print axioms SectorGap.SiteMean.repaired_low
#print axioms SectorGap.SiteMean.corrected_words
#print axioms SectorGap.SiteMean.corrected
