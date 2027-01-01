import SectorGap.ActualAverage
import SectorGap.MomentWords

/-!
# One prescription for the two tori and for both orderings

The same renormalization is used in the ordinary and ordered words.
Each uses its exact mean. The lattice supplies the grid condition
in the averaged renormalization theorem.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Symmetry
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Construct
open Recon.Quarter LatticeOpen
namespace SectorGap.SiteMean
variable {P : Programme} (X : Auxiliary P)

/-- Both entries use the mass-zero prescription. -/
def ordered : Ordered.Fields P :=
  ⟨X.R0,Ordered.meanO (zeroRen X),X.R0,Ordered.meanO (zeroRen X)⟩

def base (m : ℕ) := notes X (1 / (32 * 3 ^ m))

theorem ren (hm : P.tr.Massless) : P.R.ren = X.R0.ren := by
  rw [X.R0_massless hm]

theorem prescription (hm : P.tr.Massless) (m : ℕ) :
    Massless P (base X m) (ordered X) :=
  ⟨hm,ren X hm,rfl,rfl⟩

theorem bridge_iff (m : ℕ) :
    Ordered.ContactIsLower (tr := massless P.tr) (base X m).G (base X m).R (base X m).z
      (Ordered.atZero (ordered X).R0) (ordered X).z0 ↔
      LocalOrder.WithHigh (zeroRen X) OneMap.homogeneous :=
  LocalOrder.residual (zeroRen X) OneMap.homogeneous

/-- All conditions on the actual map and the named fields. -/
structure Setup (n : Names) (V : Label) : Prop where
  mass : P.tr.Massless
  plus : LatticeDag.Xi.PlusExact X V
  literal : ∃ c : ℂ, c ≠ 0 ∧ V.1 = c • classicalZero.mkQ LatticeGap.Xi.plusRaw
  quarter : QuarterCovariant P.R
  time : LatticeSymm.TimeFlip P.R
  axial : ∀ μ, n.R μ ∈ Label.dim 6
  variation : ∀ α k, ∀ W ∈ Label.dim k, n.δ α W ∈ Label.dim (k+1)

theorem conventions {j l : ℕ} (lat : ExplicitLattice P.tr j l) (m : ℕ)
    {n : Names} {V : Label} {s t : ℂ} (h : Setup X n V) :
    OneMap.Renorm X (base X m) ∧ ListConditions (chosen n V s t) ∧
      QuarterConditions P.R (chosen n V s t) := by
  have g : Grid (base X m) := lat.grid ⟨m,rfl⟩
  obtain ⟨a,b⟩ := assemble X (1 / (32 * 3 ^ m)) n s t V h.plus h.literal
    (ren X h.mass) h.quarter h.time h.axial h.variation
  exact ⟨a.renorm g.sites,b⟩

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.ren
#print axioms SectorGap.SiteMean.prescription
#print axioms SectorGap.SiteMean.bridge_iff
#print axioms SectorGap.SiteMean.conventions
