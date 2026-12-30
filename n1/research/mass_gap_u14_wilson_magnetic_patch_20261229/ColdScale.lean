import WilsonPatch.ColumnBudget

/-!
# At a suitable tilt the polar gain beats the full column loss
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



def coldCost (K : ℝ) := 2/3 * (log 27/2 + |K| + 14)

def newTilt (K : ℝ) (n : ℕ) := exp (coldCost K + 2*log n)

def thresholdEnergy (K : ℝ) (n : ℕ) := exp (-coldCost K + 2*log n)

theorem tilt_product (K : ℝ) (n : ℕ) [NeZero n] :
    newTilt K n * thresholdEnergy K n = (n:ℝ)^4 := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [newTilt,thresholdEnergy,←Real.exp_add,show
    coldCost K + 2*log n + (-coldCost K+2*log n) = 4*log n by ring,
    ←show (↑(4:ℕ):ℝ) = 4 by norm_num, Real.exp_nat_mul, Real.exp_log p]

theorem cold_saving_two (p : 2 ≤ n) (K : ℝ) :
    (n:ℝ)^4 + log (polarGain (newTilt K n) n) + loss K n ≤ -2*(n:ℝ)^4 := by
  have x : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have y : 2 ≤ (n:ℝ) := by exact_mod_cast p
  have q : (n:ℝ) ≤ (n:ℝ)^4 := le_self_pow₀ (by linarith) (by decide)
  have r : log (n:ℝ) ≤ (n:ℝ)^4 := (Real.log_le_self x.le).trans q
  have z : (n:ℝ)^4 ≤ 3*(n:ℝ)^4-3 := by linarith only [y,q]
  have t : 0 < newTilt K n := Real.exp_pos _
  have a := Real.log_le_log t (show newTilt K n ≤ 1+newTilt K n by linarith)
  rw [newTilt,Real.log_exp,coldCost] at a
  have e := mul_le_mul_of_nonneg_left a
    (show 0 ≤ 3*(n:ℝ)^4-3 by linarith)
  have d := polar_log_bound t.le n
  rw [newTilt,coldCost] at d
  have b := mul_le_mul_of_nonneg_right z (show 0 ≤ |K|+14 by positivity)
  have u := mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg x.le 4)
  unfold loss newTilt coldCost
  linarith only [d,e,b,r,u,pow_nonneg x.le 4]

theorem cold_saving (p : 2 ≤ n) (K : ℝ) :
    (n:ℝ)^4 + log (polarGain (newTilt K n) n) + loss K n ≤ -(n:ℝ)^4 := by
  exact (cold_saving_two p K).trans (by linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4])

theorem cold_threshold (K : ℝ) (n : ℕ) [NeZero n] :
    thresholdEnergy K n = exp (-coldCost K) * (n:ℝ)^2 := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [thresholdEnergy,Real.exp_add,show 2*log n = (↑(2:ℕ):ℝ)*log n by norm_num,
    Real.exp_nat_mul,Real.exp_log p]

#print axioms XuGap.MagneticGrid.WilsonPatch.coldCost
#print axioms XuGap.MagneticGrid.WilsonPatch.newTilt
#print axioms XuGap.MagneticGrid.WilsonPatch.thresholdEnergy
#print axioms XuGap.MagneticGrid.WilsonPatch.tilt_product
#print axioms XuGap.MagneticGrid.WilsonPatch.cold_saving_two
#print axioms XuGap.MagneticGrid.WilsonPatch.cold_saving
#print axioms XuGap.MagneticGrid.WilsonPatch.cold_threshold

end XuGap.MagneticGrid.WilsonPatch
