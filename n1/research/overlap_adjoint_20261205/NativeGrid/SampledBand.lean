import NativeCharge
import NativeSmall
import BandData

/-!
# Construct the band from the sampled field and the stationary matrix
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift torusWeight torusWeight_ge)
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignSize
variable {n : ℕ} [NeZero n] {δ : ℝ} {A : Config n}
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphProjector
open XuGap.ActualNativeStationaryGraph
open XuGap.ActualNativePositiveBandBound
variable {c g : ℝ} {G : Matrix (FullIndex n) (FullIndex n) ℂ}
open XuGap.ActualNativeTorusWeight (torusWeight_triangle)
variable {D W : ℝ} {U : Config n}

structure Stationary (G : Matrix (FullIndex n) (FullIndex n) ℂ) (W : ℝ) where
  c : ℝ
  hc : 0 ≤ c
  hr : c ≤ nativeRate
  size : 0 ≤ W
  real : nativeReal G
  rows : rowBound (stationaryWeight n c) G (W*(n:ℝ)⁻¹^2)
  cols : colBound (stationaryWeight n c) G (W*(n:ℝ)⁻¹^2)

def sampledBand (k : ℕ) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t : nativeTime D W n) (s : Stationary G W) : Band U (totalPrice D W) := by
  have d : 0 ≤ D*(n:ℝ)⁻¹^2 := by positivity
  have u := s.size
  have g : 0 ≤ W*(n:ℝ)⁻¹^2 := by positivity
  have l := loss_ready t
  have q : loss (D*(n:ℝ)⁻¹^2) < 1 := by linarith
  have m := graph_ready t
  have a := native_idem d h q k
  have b := occupied_rates d h l k s.hr
  have f := graph_rates d h l k s.hc s.hr g s.rows s.cols
  let P := occupiedNative k (seam U)
  let C := graphC P G
  let w := stationaryWeight n s.c
  refine {
    H := pullMatrix P
    C₀ := pullMatrix C
    w := pullWeight w
    hw := fun i j => torusWeight_ge n s.c s.hc (nativeSlot n i).1 (nativeSlot n j).1
    hd := fun i => torusWeight_diagonal n s.c (nativeSlot n i).1
    ht := fun i j l => torusWeight_triangle n s.c s.hc
      (nativeSlot n i).1 (nativeSlot n j).1 (nativeSlot n l).1
    hs := fun i j => torusWeight_symm n s.c (nativeSlot n i).1 (nativeSlot n j).1
    hh := (pull_mul P P).symm.trans (congrArg pullMatrix a)
    hH := (pull_star P).symm.trans (congrArg pullMatrix (native_self k (seam U)))
    hc := (pull_mul P C).symm.trans ((congrArg pullMatrix (graphC_left P G a)).trans (pull_zero n))
    ch := (pull_mul C P).symm.trans (congrArg pullMatrix (graphC_right P G a))
    A := projectionPrice
    b := graphPrice (W*(n:ℝ)⁻¹^2)
    ha := projectionPrice_pos.le
    hb := graphPrice_nonneg g
    hb' := by linarith only [m]
    hHr := pull_row P b.1
    hHc := pull_col P b.2.1
    hCr := pull_row C f.1
    hCc := pull_col C f.2
    small := graph_small t p u
    transport := ?_
    width := k
    comparison := ?_ }
  · rw [←pull_add]
    exact native_commute ((occupied_real d h q k).graph s.real)
  · intro v
    refine (price_comparison p h l k v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (norm_nonneg _))
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (graphPrice_nonneg u))

theorem sampled_fields (k : ℕ) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t : nativeTime D W n) (s : Stationary G W) :
    let b := sampledBand k p h t s
    b.H = sampledH k (seam U) ∧
    b.C₀ = pullMatrix (graphC (occupiedNative k (seam U)) G) ∧ b.width = k :=
  ⟨rfl,rfl,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sampled_fields
