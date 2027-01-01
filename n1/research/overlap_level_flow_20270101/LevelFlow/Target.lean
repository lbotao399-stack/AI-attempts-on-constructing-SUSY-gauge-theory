import LevelFlow.Recognition
import WeightTurn.Supply

/-! Compare to the actual input of the root on one lattice. Exterior equality is only required after the fit, on the same native map. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
namespace LevelFlow

variable {tr : Trajectory} {R : Renormalization tr} {d i N : ℕ} {C : Chart d}

def repeatRow : Native →ₗ[ℂ] Fam :=
  { toFun := fun g _ _ => g
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

def margin (R : Renormalization tr) (C : Chart d) : Label →ₗ[ℂ] Fam :=
  fam R - repeatRow.comp C.column

def recorded (R : Renormalization tr) (i N : ℕ) (C : Chart d) (v : Label) : Prop :=
  ∃ y, C.meets v y ∧
    fam R v - repeatRow (emit C.stamp d y) ∈ NullTwist.kernelAt tr i N

theorem recording (a : C.good) {v : Label} (p : WeightTurn.PureWeight d v) :
    recorded R i N C v ↔ margin R C v ∈ NullTwist.kernelAt tr i N := by
  constructor
  · rintro ⟨y,m,e⟩
    rw [(C.identify a p y).mp m] at e
    exact e
  · intro h
    exact ⟨C.coefficients v,C.recognize a p,h⟩

theorem native_turn (a : C.good) (v : Label) :
    familyQuarter (repeatRow (C.column v)) = repeatRow (C.column (lQuarter v)) := by
  funext x y
  ext1 γ
  rw [family_at]
  exact C.native a v γ

theorem error (a : C.good) (v : Label) :
    WeightTurn.discrepancy R v =
      familyQuarter (margin R C v) - margin R C (lQuarter v) := by
  change familyQuarter (fam R v) - fam R (lQuarter v) =
    familyQuarter (fam R v - repeatRow (C.column v)) -
      (fam R (lQuarter v) - repeatRow (C.column (lQuarter v)))
  rw [map_sub,native_turn a,sub_sub_sub_cancel_right]

end LevelFlow

#print axioms LevelFlow.recording
#print axioms LevelFlow.native_turn
#print axioms LevelFlow.error
