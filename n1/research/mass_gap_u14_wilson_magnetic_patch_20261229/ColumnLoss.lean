import WilsonPatch.GaugeLoss
import PointBand
import TwistTime

/-!
# Determinant loss and the untruncated physical wave factors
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



def emptyCost := 6 * |log (2*(2*pointCost vacuumD))|
def markedCost (p : PatchChoice) :=
  6 * |log (2*complementCost p.D p.s)| + |log 32| + 2*|log 3| + 8

theorem determinant_loss (n d : ℕ) (e : d ≤ 6*n^4) (x : ℝ) :
    -((n:ℝ)^4*(6*|log x|)) ≤ log (x⁻¹^d) := by
  rw [Real.log_pow,Real.log_inv]
  have r : (d:ℝ) ≤ 6*(n:ℝ)^4 := by exact_mod_cast e
  have a := mul_le_mul_of_nonneg_left (le_abs_self (log x)) (Nat.cast_nonneg (α:=ℝ) d)
  linarith only [a,mul_le_mul_of_nonneg_right r (abs_nonneg (log x))]

theorem pair_loss (p : PatchChoice) {x : ℝ} (h : 0 < x) (n : ℕ) [NeZero n] :
    log (x^2 * (3*(n:ℝ)^4)^2) - (n:ℝ)^4 * markedCost p ≤
      log (x^2 * ((2*complementCost p.D p.s)⁻¹^(6*n^4-4)*(1/32))) := by
  have c := complementCost_pos p.p.le p.s
  have u : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have v : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have a : log n ≤ (n:ℝ)^4 := (Real.log_le_self u.le).trans (le_self_pow₀ v (by decide))
  have f := determinant_loss n _ (Nat.sub_le (6*n^4) 4) (2*complementCost p.D p.s)
  have b := volume_one n
  have d := (le_abs_self (log 32)).trans (le_mul_of_one_le_left (abs_nonneg _) b)
  have k := (le_abs_self (log 3)).trans (le_mul_of_one_le_left (abs_nonneg _) b)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (sq_pos_of_pos h).ne'
    (by positivity),Real.log_mul (by positivity : (2*complementCost p.D p.s)⁻¹^(6*n^4-4) ≠ 0)
    (by norm_num),Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow (3*(n:ℝ)^4),
    Real.log_mul (by norm_num) (by positivity : (n:ℝ)^4 ≠ 0),Real.log_pow (n:ℝ),markedCost]
  push_cast
  linarith only [a,b,d,k,f]

#print axioms XuGap.MagneticGrid.WilsonPatch.emptyCost
#print axioms XuGap.MagneticGrid.WilsonPatch.markedCost
#print axioms XuGap.MagneticGrid.WilsonPatch.determinant_loss
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_loss

end XuGap.MagneticGrid.WilsonPatch
