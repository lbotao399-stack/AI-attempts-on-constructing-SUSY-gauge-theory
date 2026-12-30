import WilsonPatch.GaugeLoss
import WilsonPatch.OrbitSector

/-!
# Nine logarithms per site from orbit averaging, with the last link counted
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



def singleCost (M : ℕ) := log 8 + 3 * log (16*(M:ℝ)+1)

def volumeCost (M : ℕ) := 4 * singleCost M + 3

theorem single_cost_nonneg (M : ℕ) : 0 ≤ singleCost M := by
  unfold singleCost
  exact add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))

theorem single_cost (M n : ℕ) [NeZero n] :
    - (singleCost M + 3*log n) ≤ log (linkPrice (8*M*n)) := by
  have x : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have y : (0:ℝ) < n := by linarith
  rw [linkPrice,Real.log_inv,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have h := Real.log_le_log (show 0 < 2 * (↑(8*M*n:ℕ):ℝ) + 1 by positivity)
    (show (2 * (↑(8*M*n:ℕ):ℝ) + 1) ≤ (16*(M:ℝ)+1)*n by push_cast; linarith)
  rw [Real.log_mul (by positivity) y.ne'] at h
  unfold singleCost
  push_cast at h ⊢
  linarith

theorem volume_loss (M n : ℕ) [NeZero n] :
    -((n:ℝ)^4*(9*log n+volumeCost M)) ≤ log (orbitVolume M n) := by
  have x : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have t : (n:ℝ) ≤ (n:ℝ)^4 := le_self_pow₀ x (by decide)
  have u := (Real.log_le_self (zero_le_one.trans x)).trans t
  have y := mul_le_mul_of_nonneg_right (x.trans t) (single_cost_nonneg M)
  rw [orbitVolume,Real.log_pow,volumeCost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_cost M n) (Nat.cast_nonneg _))
  push_cast
  linarith only [u,y]

def sectorCost (M : ℕ) (B D t : ℝ) := volumeCost M + gaugeCost B D + t

theorem sector_loss (m : 0 < M) (d : 0 ≤ D) (r : 0 ≤ β) (g : β ≤ B*(n:ℝ)^2)
    {x y : ℝ} (p : 0 < x) (q : 0 < y)
    (a : log x - (n:ℝ)^4*t ≤ log y) (e : sectorCost M B D t ≤ K) :
    baseline β n * exp (-loss K n) * x ≤
      orbitVolume M n * (gaugeFloor n β (D+4*(M:ℝ)⁻¹*n) * y) := by
  have b := baseline_pos β n
  have f := orbit_volume_pos M n
  have h := gaugeFloor_pos n β (D+4*(M:ℝ)⁻¹*n)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) p.ne',Real.log_mul b.ne' (by positivity),Real.log_exp,
    Real.log_mul f.ne' (by positivity),Real.log_mul h.ne' q.ne']
  unfold sectorCost at e
  unfold loss
  linarith only [a,volume_loss M n,gauge_loss m d r g,mul_le_mul_of_nonneg_left e
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4)]

#print axioms XuGap.MagneticGrid.WilsonPatch.singleCost
#print axioms XuGap.MagneticGrid.WilsonPatch.volumeCost
#print axioms XuGap.MagneticGrid.WilsonPatch.single_cost_nonneg
#print axioms XuGap.MagneticGrid.WilsonPatch.single_cost
#print axioms XuGap.MagneticGrid.WilsonPatch.volume_loss
#print axioms XuGap.MagneticGrid.WilsonPatch.sectorCost
#print axioms XuGap.MagneticGrid.WilsonPatch.sector_loss

end XuGap.MagneticGrid.WilsonPatch
