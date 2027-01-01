import LevelFlow.Aligned
import ReadingFit.Short

/-! Use the exact weight subspaces of the classical quotient from the programme, including all derivative labels. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

abbrev Space (n : ℕ) := LinearMap.range (WeightTurn.part n)
abbrev Field (n : ℕ) : Type := ↥(Space n)

def send (n : ℕ) : Label →ₗ[ℂ] Field n := (WeightTurn.part n).rangeRestrict

def takeLabel (n : ℕ) : Field n →ₗ[ℂ] Label := (Space n).subtype

theorem part_at (n : ℕ) (v : Label) : takeLabel n (send n v) = WeightTurn.part n v := rfl

theorem homogeneous (n : ℕ) (v : Field n) : WeightTurn.PureWeight n (takeLabel n v) := by
  obtain ⟨x,e⟩ := v.2
  change WeightTurn.PureWeight n v.val
  rw [← e]
  exact WeightTurn.homogeneous_part _ _

def quarter (n : ℕ) : Module.End ℂ (Field n) := (send n).comp (lQuarter.comp (takeLabel n))

theorem quarter_val (n : ℕ) (v : Field n) :
    takeLabel n (quarter n v) = lQuarter (takeLabel n v) :=
  (homogeneous n v).phase

theorem sector (n : ℕ) (v : Label) : send n (lQuarter v) = quarter n (send n v) := by
  apply (Space n).subtype_injective
  exact (WeightTurn.phase_part _ _).trans (quarter_val n (send n v)).symm

theorem physical {J : Label →ₗ[ℂ] Raw} (u : WeightTurn.Lift J) (n : ℕ) (v : Field n) :
    J (takeLabel n (quarter n v)) = rawQuarter (J (takeLabel n v)) := by
  rw [quarter_val,u.phase]

end LevelFlow

#print axioms LevelFlow.part_at
#print axioms LevelFlow.homogeneous
#print axioms LevelFlow.quarter_val
#print axioms LevelFlow.sector
#print axioms LevelFlow.physical
