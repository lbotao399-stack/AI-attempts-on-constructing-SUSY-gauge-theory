import PressureDrift.Slack

/-! Equality in the displacement calculation is possible for the two affine prediction inequalities. The pair here concerns only real readings. No physical fit is asserted. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def firstLine (x : ℝ) := 78400/399 + (398/399)*(x-1000)

def secondLine (x : ℝ) := (400/399)*(x-800)

theorem edge :
    TrialShift.budget 0 1600 400 (78400/399) 0 0 0 ∧
    (∀ x, 399 * |firstLine x - (78400/399 + (x-target 0 1600 400))| ≤ |x-target 0 1600 400|) ∧
    (∀ y, 399 * |secondLine y - (y-mid 0 1600)| ≤ |y-mid 0 1600|) ∧
    StrictMono firstLine ∧ StrictMono secondLine ∧
    400 ∈ Icc (0+400:ℝ) (0+3*400+400/400) ∧
    ∀ y, firstLine 400 = secondLine y ↔ y = 400 - 400/400 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [TrialShift.budget, abs_of_nonneg]
  · intro x
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 399),← abs_mul]
    rw [show |x - target 0 1600 400| = |-(x-target 0 1600 400)| by rw [abs_neg]]
    apply le_of_eq
    congr 1
    unfold firstLine target mid
    norm_num
    ring
  · intro y
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 399),← abs_mul]
    apply le_of_eq
    congr 1
    unfold secondLine mid
    ring
  · intro x y h
    unfold firstLine
    linarith
  · intro x y h
    unfold secondLine
    linarith
  · norm_num [Set.mem_Icc]
  · intro y
    unfold firstLine secondLine
    constructor <;> intro h <;> linarith

end PressureDrift

#print axioms PressureDrift.edge
