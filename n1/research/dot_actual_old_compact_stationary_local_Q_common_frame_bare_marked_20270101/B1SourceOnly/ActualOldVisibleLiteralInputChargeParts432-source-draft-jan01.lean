import ActualOldVisiblePhysicalMarkedReadRegistration432
import ActualOldLabelQuarterPartsPhysicalLift432

/-! The four charge pieces are now the literal pre-existing input label
projectors, not assumptions and not projections of any fitted output.
Field n is the actual positive homogeneous range and origin is the
literal ColumnTwist projected covered field of the same label. -/
noncomputable section
open scoped BigOperators
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow WeightTurn OrderedIndex
namespace ActualOldVisiblePhysical432

def actualQuarterFin432 : Fin 4 ≃ ZMod 4 := ZMod.finEquiv 4

def actualFieldChargeParts432 (n : ℕ) (v : Field n) : ChargeParts (quarter n) v where
  piece := fun k => send n (actualOldLabelQuarterPart432
    (actualQuarterFin432 k) (takeLabel n v))
  eigenvalue := fun k => actualOldQuarterCharacter432 (actualQuarterFin432 k)
  total := by
    rw [← map_sum]
    rw [Equiv.sum_comp actualQuarterFin432, actualOldLabelQuarterPartsSum432]
    apply (Space n).subtype_injective
    change takeLabel n (send n (takeLabel n v)) = takeLabel n v
    exact homogeneous n v
  eigen := by
    intro k
    rw [← sector, actualOldLabelQuarterPartEigen432, map_smul]

def actualOriginChargeParts432 {d : ℕ} (A : Start d)
    (hLift : WeightTurn.Lift A.lift) (v : Label) :
    ChargeParts (rawQuarter : Module.End ℂ Raw) (VisibleFlow.origin A v) where
  piece := fun k => VisibleFlow.origin A
    (actualOldLabelQuarterPart432 (actualQuarterFin432 k) v)
  eigenvalue := fun k => actualOldQuarterCharacter432 (actualQuarterFin432 k)
  total := by
    rw [← map_sum]
    rw [Equiv.sum_comp actualQuarterFin432, actualOldLabelQuarterPartsSum432]
  eigen := by
    intro k
    rw [← VisibleFlow.origin_turn A hLift, actualOldLabelQuarterPartEigen432, map_smul]

theorem actualFieldChargeParts_physicalLift432 (n : ℕ) (v : Field n)
    (J : Label →ₗ[ℂ] Raw) (hJ : WeightTurn.Lift J) (k : Fin 4) :
    rawQuarter (J (takeLabel n ((actualFieldChargeParts432 n v).piece k))) =
      (actualFieldChargeParts432 n v).eigenvalue k •
        J (takeLabel n ((actualFieldChargeParts432 n v).piece k)) := by
  rw [← LevelFlow.physical hJ, (actualFieldChargeParts432 n v).eigen,
    map_smul,map_smul]

end ActualOldVisiblePhysical432
