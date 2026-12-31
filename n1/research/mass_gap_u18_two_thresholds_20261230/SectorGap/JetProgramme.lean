import SectorGap.BlockProgramme
import SectorGap.JetRenSymmetry

/-!
# A choice of ordinary scheme before imposing the analytic estimates

Start with a symmetric input on the selected trajectory. Apply the
closest grouped lift before forming selections and setting up the
large-torus tests. The mixture and all estimates concern that
specific map. No limit is transferred between representatives.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag BoundsSplit FieldNodes Split NameList Construct
open Recon.Quarter
open SectorGap.LocalOrder.Jets (adjust adjust_plus adjust_quarter adjust_time adjusted_support)
namespace SectorGap.SiteMean

def liftProgramme {tr : Trajectory} (R : Renormalization tr) (L : Selection (adjust R) → Mixture) :
    Programme := ⟨tr,adjust R,L⟩

variable {P : Programme} (X : Auxiliary P)

structure LiftSetup (R : Renormalization P.tr) (n : Names) (V : Label) : Prop where
  mass : P.tr.Massless
  uses : P.R = adjust R
  plus : ∀ i N, R.ren i N V = Finsupp.single [] ((X.Z i N : ℂ) • LatticeGap.Xi.plusRaw)
  literal : ∃ c : ℂ, c ≠ 0 ∧ V.1 = c • classicalZero.mkQ LatticeGap.Xi.plusRaw
  quarter : QuarterCovariant R
  time : LatticeSymm.TimeFlip R
  axial : ∀ μ, n.R μ ∈ Label.dim 6
  variation : ∀ α k, ∀ W ∈ Label.dim k, n.δ α W ∈ Label.dim (k+1)

theorem lift_setup {R : Renormalization P.tr} {n : Names} {V : Label}
    (h : LiftSetup X R n V) : Setup X n V := by
  refine ⟨h.mass,?_,h.literal,?_,?_,h.axial,h.variation⟩
  · intro i N
    rw [X.R0_massless h.mass,h.uses]
    exact adjust_plus R i N V _ (h.plus i N)
  · rw [h.uses]
    exact adjust_quarter R h.quarter
  rw [h.uses]
  exact adjust_time R h.time

theorem lift_support {R : Renormalization P.tr} {n : Names} {V : Label}
    (h : LiftSetup X R n V) : LocalOrder.Wick.Support (zeroRen X) OneMap.homogeneous := by
  unfold zeroRen
  rw [X.R0_massless h.mass,h.uses]
  exact adjusted_support R _

structure LiftTests (op : Selection P.R → Moves) (m : ℕ) (n : Names) : Prop where
  filled : Ordered.FilledCellsO ((grouped X).notes (base X m))
  reflection : Ordered.ReflectionPositiveO ((grouped X).notes (base X m))
  many : Ordered.ManyFieldsO ((grouped X).notes (base X m))
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P (grouped X).R (opsOf op)
  flux : Energy.FluxFormulaHalf (base X m) n
  ward : Ordered.WardBesideHalf P (grouped X).R n
  pair : MomentTest.Single X 1
  periodic : PeriodBaire.Moments X
  paired : Fit.Paired X

def Lifted : Prop :=
  ∃ (R : Renormalization P.tr) (op : Selection P.R → Moves) (m : ℕ) (n : Names) (s t : ℂ) (V : Label),
    LiftSetup X R n V ∧ LiftTests X op m (chosen n V s t) ∧
    Remaining P op X (chosen n V s t) (grouped X) ∧
    (AxisTest.Signal (zeroRen X) (chosen n V s t) ∨
      (Probe.Paths (zeroRen X) (chosen n V s t) ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X))))

theorem lift_grouped (h : Lifted X) : Grouped X := by
  obtain ⟨R,op,m,n,s,t,V,a,b,c,d⟩ := h
  exact ⟨op,m,n,s,t,V,lift_setup X a,
    ⟨lift_support X a,b.filled,b.reflection,b.many,b.rotation,b.flux,b.ward,b.pair,b.periodic,b.paired⟩,
    c,d⟩

theorem of_lift {j l : ℕ} (lat : ExplicitLattice P.tr j l) (h : Lifted X) :
    MomentBlueprint X := of_grouped X lat (lift_grouped X h)

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.lift_setup
#print axioms SectorGap.SiteMean.lift_support
#print axioms SectorGap.SiteMean.lift_grouped
#print axioms SectorGap.SiteMean.of_lift
