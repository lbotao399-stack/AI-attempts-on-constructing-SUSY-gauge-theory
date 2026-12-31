import SectorGap.Contract
import SectorGap.MomentSingle

/-!
# A literal one-list alternative to the word input

Only the small-torus pair field differs from WordInputs. Both
directions retain the same moves, names, subtractions and fields.
-/

noncomputable section
open MeasureTheory Filter Set GoT LatticeGap LatticeDag
namespace SectorGap

section
open GoT.Theory LatticeGap.Xi BoundsSplit FieldNodes Split NameList Construct

structure MomentWords (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- choices
  renorm : OneMap.Renorm X D
  list : ListConditions n
  -- words on the large torus
  prescription : (Ordered.Contact D o ∧ Ordered.MassComparisonO o.R o.z (o.notes D)) ∨
    (LatticeOpen.Massless P D o ∧ Ordered.ContactIsLower (tr := massless P.tr)
      D.G D.R D.z (Ordered.atZero o.R0) o.z0)
  filled : Ordered.FilledCellsO (o.notes D)
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  flux : Energy.FluxFormulaHalf D n
  ward : Ordered.WardBesideHalf P o.R n
  -- the small torus
  pair : MomentTest.Single X 1
  periodic : PeriodBaire.Moments X
  paired : Fit.Paired X

theorem same_words {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
    {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P} :
    MomentWords P op D X n o ↔ WordInputs P op D X n o := by
  have k := MomentTest.single_iff X (s := 1) one_pos
  constructor
  · intro a
    exact ⟨a.renorm,a.list,a.prescription,a.filled,a.reflection,a.many,a.rotation,
      a.flux,a.ward,k.mp a.pair,a.periodic,a.paired⟩
  · intro a
    exact ⟨a.renorm,a.list,a.prescription,a.filled,a.reflection,a.many,a.rotation,
      a.flux,a.ward,k.mpr a.pair,a.periodic,a.paired⟩

end

def MomentBlueprint {P : Programme} (X : LatticeGap.Xi.Auxiliary P) : Prop :=
  (∃ op D n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ MomentWords P op D X n o ∧
    Remaining P op X n o ∧
      (AxisTest.Signal (zeroRen X) n ∨ (Probe.Paths (zeroRen X) n ∧
        (Point.Two (zeroRen X) ∨ Point.Regulator (zeroRen X)))))

theorem same_blueprint {P : Programme} (X : LatticeGap.Xi.Auxiliary P) :
    MomentBlueprint X ↔ Blueprint X := by
  simp only [MomentBlueprint,Blueprint,same_words]

end SectorGap

#print axioms SectorGap.same_words
#print axioms SectorGap.same_blueprint
