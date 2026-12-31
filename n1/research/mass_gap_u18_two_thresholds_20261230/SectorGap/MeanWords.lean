import SectorGap.MeanPrescription
import SectorGap.PlainReadings

/-!
# The remaining measurements with explicit currents and exact means

Only the large-torus estimate containing a high coefficient survives
from the ordering comparison. The derivative and point tests still
range over the selections of the original programme.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag BoundsSplit FieldNodes Split NameList Construct
namespace SectorGap.SiteMean
variable {P : Programme} (X : Auxiliary P)

/-- The same ordered prescription appears in all seven large-torus tests. -/
structure Measurements (op : Selection P.R → Moves) (m : ℕ) (n : Names) : Prop where
  high : LocalOrder.WithHigh (zeroRen X) OneMap.homogeneous
  filled : Ordered.FilledCellsO ((ordered X).notes (base X m))
  reflection : Ordered.ReflectionPositiveO ((ordered X).notes (base X m))
  many : Ordered.ManyFieldsO ((ordered X).notes (base X m))
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P X.R0 (opsOf op)
  flux : Energy.FluxFormulaHalf (base X m) n
  ward : Ordered.WardBesideHalf P X.R0 n
  pair : MomentTest.Single X 1
  periodic : PeriodBaire.Moments X
  paired : Fit.Paired X

theorem words {j l : ℕ} (lat : ExplicitLattice P.tr j l) (m : ℕ)
    {n : Names} {V : Label} {op : Selection P.R → Moves} {s t : ℂ}
    (h : Setup X n V) (u : Measurements X op m (chosen n V s t)) :
    MomentWords P op (base X m) X (chosen n V s t) (ordered X) := by
  obtain ⟨a,k,_⟩ := conventions X lat m (s := s) (t := t) h
  exact ⟨a,k,Or.inr ⟨prescription X h.mass m,(bridge_iff X m).mpr u.high⟩,
    u.filled,u.reflection,u.many,u.rotation,u.flux,u.ward,u.pair,u.periodic,u.paired⟩

/-- The listed reality, phase and coupling constraints are not extra
properties of an abstract current in a limit theory. The two numbers
already determine both chiralities on the finite boxes. -/
def Recorded : Prop :=
  ∃ (op : Selection P.R → Moves) (m : ℕ) (n : Names) (s t : ℂ) (V : Label),
    Setup X n V ∧ Measurements X op m (chosen n V s t) ∧
    Remaining P op X (chosen n V s t) (ordered X) ∧
    (AxisTest.Signal (zeroRen X) (chosen n V s t) ∨
      (Probe.Paths (zeroRen X) (chosen n V s t) ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X))))

theorem recorded {j l : ℕ} (lat : ExplicitLattice P.tr j l) (h : Recorded X) :
    MomentBlueprint X := by
  obtain ⟨op,m,n,s,t,V,a,b,c,d⟩ := h
  exact ⟨op,base X m,chosen n V s t,ordered X,⟨m,rfl⟩,words X lat m a b,c,d⟩

theorem current_name (n : Names) (V : Label) (s t : ℂ) :
    (chosen n V s t).J = LatticeSymm.current s t ∧
    (chosen n V s t).Jb = FiniteCell.adjoint (chosen n V s t).J :=
  ⟨rfl,rfl⟩

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.words
#print axioms SectorGap.SiteMean.recorded
#print axioms SectorGap.SiteMean.current_name
