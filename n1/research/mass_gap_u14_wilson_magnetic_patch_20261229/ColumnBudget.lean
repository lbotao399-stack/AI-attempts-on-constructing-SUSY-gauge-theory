import WilsonPatch.ColumnTilt

/-!
# A small-energy estimate using the gauge orbit volume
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



def loss (K : ℝ) (n : ℕ) := (n:ℝ)^4*(9*log n + K)

def budget (K : ℝ) (z : Column b) : Prop :=
  0 < z.scale ∧ baseline b.β b.side * exp (-loss K b.side) * z.scale ≤ z.integral

theorem budget.positive {z : Column b} (a : budget K z) : 0 < z.integral :=
  (mul_pos (mul_pos (baseline_pos _ _) (Real.exp_pos _)) a.1).trans_le a.2

theorem tilt_share_bound {z : Column b} (a : budget K z) (g : 0 ≤ β)
    {s : Set (Config b.side)} (m : MeasurableSet s)
    (h : ∀ A ∈ s, (β-b.β)*action A ≤ t) :
    share z s ≤ exp (t + log (polarGain β b.side) + loss K b.side) := by
  have v := baseline_pos b.β b.side
  have u := (tilt_price z g m h).trans_eq (show
      baseline b.β b.side * (exp t * polarGain β b.side) * z.scale =
        exp (t + log (polarGain β b.side) + loss K b.side) *
        (baseline b.β b.side * exp (-loss K b.side) * z.scale) by
    rw [Real.exp_add,Real.exp_add,Real.exp_log (polar_pos _ _),Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring)
  exact (div_le_iff₀ a.positive).mpr (u.trans
    (mul_le_mul_of_nonneg_left a.2 (Real.exp_pos _).le))

theorem polar_log_bound (g : 0 ≤ β) (n : ℕ) [NeZero n] :
    log (polarGain β n) ≤ (3*(n:ℝ)^4-3)*(log 27/2 - 3/2*log (1+β)) := by
  have a : 3 ≤ 3*n^4 := by have := NeZero.pos n; nlinarith [show 0 < n^4 by positivity]
  rw [polarGain,Real.log_pow,Nat.cast_sub a,Nat.cast_mul,Nat.cast_pow]
  have t : (0:ℝ) ≤ 3*n^4-3 := sub_nonneg.mpr (by exact_mod_cast a)
  push_cast
  exact mul_le_mul_of_nonneg_left (polar_log g) t

#print axioms XuGap.MagneticGrid.WilsonPatch.loss
#print axioms XuGap.MagneticGrid.WilsonPatch.budget
#print axioms XuGap.MagneticGrid.WilsonPatch.budget.positive
#print axioms XuGap.MagneticGrid.WilsonPatch.tilt_share_bound
#print axioms XuGap.MagneticGrid.WilsonPatch.polar_log_bound

end XuGap.MagneticGrid.WilsonPatch
