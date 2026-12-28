import NativeCompare
import XuGap.ActualNativePositiveBandBound
import XuGap.ActualNativeStationaryGraph

/-!
# The complementary projection at a uniform positive rate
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

def projectionPrice := 2 + 12*nativeMoment 0

theorem projectionPrice_pos : 0 < projectionPrice := by
  have a := nativeMoment_nonneg 0
  unfold projectionPrice
  positivity

theorem projection_ceiling (d : 0 ≤ δ) (q : loss δ ≤ 1/2) :
    1+(1+12*nativeMoment 0*(1+loss δ/(1-loss δ)))/2 ≤ projectionPrice := by
  have t : loss δ/(1-loss δ) ≤ 1 :=
    (loss_half d q).trans (by linarith)
  unfold projectionPrice
  linarith only [mul_le_mul_of_nonneg_left t (nativeMoment_nonneg 0)]

theorem occupied_rates (d : 0 ≤ δ) (h : loops A δ) (q : loss δ ≤ 1/2) (k : ℕ)
    (r : c ≤ nativeRate) :
    let H := occupiedNative k A
    let a := projectionPrice
    rowBound (stationaryWeight n c) H a ∧ colBound (stationaryWeight n c) H a ∧
    rowBound (stationaryWeight n c) (1-H) (1+a) ∧
    colBound (stationaryWeight n c) (1-H) (1+a) := by
  let P := positiveProjection _ (sign_hermitian k A)
  have e : 1-occupiedNative k A = P := by rw [occupiedNative,sub_sub_cancel]
  obtain ⟨u,v,w,z⟩ := positiveBand_rowCol n k (nativeU A) δ d (native_norm A)
    (native_star A) (native_concat d h) (show loss δ < 1 by linarith)
  have t := projection_ceiling d q
  have b : (1+12*nativeMoment 0*(1+loss δ/(1-loss δ)))/2 ≤ 1+projectionPrice :=
    by linarith only [t]
  refine ⟨fun i => (rowBound_lower_rate n c r _ _ w i).trans t,
    fun i => (colBound_lower_rate n c r _ _ z i).trans t,?_,?_⟩
  · rw [e]
    exact fun i => (rowBound_lower_rate n c r _ _ u i).trans b
  · rw [e]
    exact fun i => (colBound_lower_rate n c r _ _ v i).trans b

def graphPrice (g : ℝ) := (1+projectionPrice)*g*projectionPrice

theorem graphPrice_nonneg (hg : 0 ≤ g) : 0 ≤ graphPrice g := by
  have a := projectionPrice_pos
  unfold graphPrice
  positivity

theorem graph_rates (d : 0 ≤ δ) (h : loops A δ) (q : loss δ ≤ 1/2) (k : ℕ)
    (hc : 0 ≤ c) (r : c ≤ nativeRate) (hg : 0 ≤ g)
    (u : rowBound (stationaryWeight n c) G g) (v : colBound (stationaryWeight n c) G g) :
    let C := graphC (occupiedNative k A) G
    rowBound (stationaryWeight n c) C (graphPrice g) ∧
    colBound (stationaryWeight n c) C (graphPrice g) := by
  obtain ⟨a,b,e,f⟩ := occupied_rates d h q k r
  exact native_graphC_bounds n c hc _ _ _ _ projectionPrice_pos.le hg a b e f u v

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.projectionPrice_pos
#print axioms XuGap.MagneticGrid.projection_ceiling
#print axioms XuGap.MagneticGrid.occupied_rates
#print axioms XuGap.MagneticGrid.graphPrice_nonneg
#print axioms XuGap.MagneticGrid.graph_rates
