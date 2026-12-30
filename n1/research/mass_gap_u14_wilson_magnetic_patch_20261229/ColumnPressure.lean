import WilsonPatch.SectorBudget
import WilsonPatch.HotScale

/-!
# A common entropy interval for the two original normalized columns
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



def freeCost (z : Column b) : ℝ :=
  log (baseline b.β b.side) + log z.scale - log z.integral

theorem free_interval {z : Column b} (a : budget K z) (q : b.β ≤ B*(b.side:ℝ)^2) :
    loss K b.side - (b.side:ℝ)^4 * excess K B b.β b.side ≤ freeCost z ∧
      freeCost z ≤ loss K b.side := by
  obtain ⟨c⟩ := constant_exists
  have x := a.positive
  have t := a.1
  have d := baseline_pos b.β b.side
  have e := polar_pos b.β b.side
  have l := Real.log_le_log (mul_pos (mul_pos d (Real.exp_pos _)) t) a.2
  have u := Real.log_le_log x (integral_upper b c z)
  rw [Real.log_mul (by positivity) t.ne',Real.log_mul d.ne' (by positivity),Real.log_exp] at l
  rw [Real.log_mul (by positivity) t.ne',Real.log_mul d.ne' e.ne'] at u
  unfold freeCost
  exact ⟨by linarith only [u,entropy_cost b.nonneg q K],by linarith only [l]⟩

theorem same_order {z w : Column b} (a : budget K z) (d : budget K w)
    (q : b.β ≤ B*(b.side:ℝ)^2) :
    |log (z.integral / w.integral) - log (z.scale / w.scale)| ≤
      (b.side:ℝ)^4 * excess K B b.β b.side := by
  obtain ⟨r,t⟩ := free_interval a q
  obtain ⟨h,u⟩ := free_interval d q
  unfold freeCost at r t h u
  rw [Real.log_div a.positive.ne' d.positive.ne',Real.log_div a.1.ne' d.1.ne',abs_le]
  constructor <;> linarith only [r,t,h,u]

theorem original_log (m : 0 < M) (a : fineTime p M b.side) (q : b.β ≤ B*(b.side:ℝ)^2) :
    |log (b.quotient (3^p.j)) - log (b.mass^2 * (3*(b.side:ℝ)^4)^2)| ≤
      (b.side:ℝ)^4 * excess (commonCost p M B) B b.β b.side := by
  have t := same_order (pair_budget m a q) (vacuum_budget m a q) q
  rw [show b.vac.scale = 1 from rfl,div_one] at t
  exact t

#print axioms XuGap.MagneticGrid.WilsonPatch.freeCost
#print axioms XuGap.MagneticGrid.WilsonPatch.free_interval
#print axioms XuGap.MagneticGrid.WilsonPatch.same_order
#print axioms XuGap.MagneticGrid.WilsonPatch.original_log

end XuGap.MagneticGrid.WilsonPatch
