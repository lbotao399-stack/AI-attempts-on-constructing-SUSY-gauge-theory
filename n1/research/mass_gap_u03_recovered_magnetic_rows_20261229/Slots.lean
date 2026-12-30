import Recovered.Estimate
import XuGap.ActualStationaryCompleteRosterHistory948

/-! Use the original slot coefficients, marks and terminal mass on the same configuration. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}

structure SlotMap (T : RootedRoster k a) (n : ℕ) where
  rows : Slot n ≃ T.X
  mark : T.M → LoopSlot n
  lengths : charged T.F T.d T.ρ mark

def SlotMap.read (P : SlotMap T n) (A : Config n) : Op n := fun i j =>
  T.F.read (sample A P.mark) (P.rows i) (P.rows j)

theorem roster_budget (R : RootedRoster k a) :
    letI := R.finite
    budget R.F R.d R.ρ a R.mass := by
  letI := R.finite
  letI := R.nonempty
  exact actual_mass_budget R.F R.d R.ρ a R.hsum

theorem slot_edges (P : SlotMap T n) (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (ha : 0 ≤ a) (h : window n k a) :
    T.F.absRead (sample A P.mark) ∧
    edges (P.read A) (T.mass * (markPrice s * (n:ℝ)⁻¹^2)) := by
  letI := T.finite
  have y := family_edges q T.d_nonneg T.ρ_nonneg ha P.lengths h (roster_budget T)
  exact ⟨y.1, edges_map y.2 P.rows (fun _ _ => rfl)⟩

def realSlots (T : RootedRoster k a) (rows : Slot n ≃ T.X)
    (mark : T.M → LoopSlot n)
    (hw : ∀ x m, (mark m).long = true → (n:ℝ) ≤ T.ρ x m) : SlotMap T n :=
  ⟨rows, mark, intrinsic _ T.d_nonneg hw⟩

#print axioms XuGap.MagneticGrid.Recovered.SlotMap
#print axioms XuGap.MagneticGrid.Recovered.SlotMap.read
#print axioms XuGap.MagneticGrid.Recovered.roster_budget
#print axioms XuGap.MagneticGrid.Recovered.slot_edges
#print axioms XuGap.MagneticGrid.Recovered.realSlots

end XuGap.MagneticGrid.Recovered
end
