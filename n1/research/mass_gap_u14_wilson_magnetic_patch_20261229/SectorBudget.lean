import WilsonPatch.ColumnLoss
import WilsonPatch.VolumeLoss
import WilsonPatch.OrbitPair

/-!
# One entropy bound on the actual magnetic Pfaffian and ordered two-source columns
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



def commonCost (p : PatchChoice) (M : ℕ) (B : ℝ) :=
  max (sectorCost M B 0 emptyCost) (sectorCost M B (chartPrice p.s) (markedCost p))

theorem vacuum_budget (m : 0 < M) (a : fineTime p M b.side) (q : b.β ≤ B*(b.side:ℝ)^2) :
    budget (commonCost p M B) b.vac := by
  refine ⟨zero_lt_one,le_trans ?_ (orbit_vacuum m a.1 a.2.2.1)⟩
  apply sector_loss m le_rfl b.nonneg q zero_lt_one (empty_floor_pos b.side)
    _ (le_max_left _ (sectorCost M B (chartPrice p.s) (markedCost p)))
  rw [Real.log_one,zero_sub]
  exact determinant_loss _ _ le_rfl _

theorem pair_budget (m : 0 < M) (a : fineTime p M b.side) (q : b.β ≤ B*(b.side:ℝ)^2) :
    budget (commonCost p M B) (b.pair (3^p.j)) := by
  have z := (micro_mass b).2
  have h : (0:ℝ) < b.side := Nat.cast_pos.mpr (micro_side b)
  have t : 0 < b.mass^2 * (3*(b.side:ℝ)^4)^2 := by positivity
  refine ⟨t,le_trans ?_ (orbit_pair (p:=p) m a.2.1 a.2.2.2)⟩
  exact sector_loss m (chart_positive p.s).le b.nonneg q t (marked_floor_pos p _ z)
    (pair_loss p z _) (le_max_right _ _)

#print axioms XuGap.MagneticGrid.WilsonPatch.commonCost
#print axioms XuGap.MagneticGrid.WilsonPatch.vacuum_budget
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_budget

end XuGap.MagneticGrid.WilsonPatch
