import WilsonPatch.ColumnBudget

/-!
# Comparison of Wilson and fermion entropy on the magnetic side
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



def excess (K B β : ℝ) (n : ℕ) :=
  9*log n - 9/2*log (1+β) + K + 3*log 27/2 + 9/2*B

theorem log_max (r : 0 ≤ β) (h : β ≤ B*(n:ℝ)^2) :
    log (1+β) ≤ B*(n:ℝ)^4 := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have a : 0 < (n:ℝ)^2 := by positivity
  have c : 0 ≤ B := nonneg_of_mul_nonneg_left (r.trans h) a
  have t := Real.log_le_sub_one_of_pos (show 0 < 1+β by positivity)
  have y : (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ u (by decide)
  linarith only [t,h,mul_le_mul_of_nonneg_left y c]

theorem entropy_cost (r : 0 ≤ β) (h : β ≤ B*(n:ℝ)^2) (K : ℝ) :
    log (polarGain β n) + loss K n ≤ (n:ℝ)^4 * excess K B β n := by
  have p := polar_log_bound r n
  have q := log_max r h
  have t : 0 ≤ log 27 := Real.log_nonneg (by norm_num)
  unfold loss excess
  linarith only [p,q,t]

def hotCost (K B β : ℝ) (n : ℕ) := 2 * (2 + excess K B (β/2) n)

def ceilingCost (K B D : ℝ) :=
  2 * (2 + (-(9/2)*log (D/2) + K + 3*log 27/2 + 9/2*B))

theorem hot_ceiling (d : 0 < D) (h : D*(n:ℝ)^2 ≤ β) (K B : ℝ) :
    hotCost K B β n ≤ ceilingCost K B D := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have e := Real.log_le_log (show 0 < D/2 * (n:ℝ)^2 by positivity)
    (show D/2 * (n:ℝ)^2 ≤ 1+β/2 by linarith only [h])
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at e
  push_cast at e
  unfold hotCost ceilingCost excess
  linarith only [e]

theorem hot_saving (r : 0 ≤ β) (h : β ≤ B*(n:ℝ)^2) (K : ℝ) :
    -(hotCost K B β n * (n:ℝ)^4 / 2) + log (polarGain (β/2) n) + loss K n ≤
    -2*(n:ℝ)^4 := by
  have e := entropy_cost (show 0 ≤ β/2 by positivity) (show β/2 ≤ B*(n:ℝ)^2 by linarith) K
  unfold hotCost
  linarith only [e]

#print axioms XuGap.MagneticGrid.WilsonPatch.excess
#print axioms XuGap.MagneticGrid.WilsonPatch.log_max
#print axioms XuGap.MagneticGrid.WilsonPatch.entropy_cost
#print axioms XuGap.MagneticGrid.WilsonPatch.hotCost
#print axioms XuGap.MagneticGrid.WilsonPatch.ceilingCost
#print axioms XuGap.MagneticGrid.WilsonPatch.hot_ceiling
#print axioms XuGap.MagneticGrid.WilsonPatch.hot_saving

end XuGap.MagneticGrid.WilsonPatch
