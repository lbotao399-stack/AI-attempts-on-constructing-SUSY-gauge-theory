import SeaChiral.Window
import SeaChiral.Normal

/-! The same window allows the physical vacuum at each mass in the partition. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (U : r.gaugeConfig) {t D : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1) {c : ℝ} (hc : c ∈ spectrumRows U)
variable {v w : ι → ℂ} (hv : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (hw : ∑ i ∈ I, ‖w i‖^2 ≤ 1)
include ht hu hc hv hw


theorem low_divided {d : ℝ} (hd : d^2 < 1) (lo : c^2 ≤ d^2)
    (N : ℕ) (q : ℕ → ℝ) (ord : Monotone q) (a : 0 ≤ q 0) (b : q N ≤ t) :
    length (fun m => (factorAt r m : ℂ) * value r (synthesis I F v) (synthesis I F w) U m c) N q ≤
      3 * (reach t d * atHeight r I F U t c) := by
  have h := change_divisor r hu (fun m => value r (synthesis I F v) (synthesis I F w) U m c) N q ord a b
    (fun _ hm => low_cell r I F U ht hu hc hv hw hd lo hm)
  apply h.trans
  have z := mul_nonneg (show 0 ≤ reach t d from Real.sqrt_nonneg _)
    (atHeight_nn r I F U ht hu c)
  have y := mul_le_of_le_one_left z (fraction_range r le_rfl ht.le hu).2.le
  linarith only [y,low_path r I F U ht hu hc hv hw hd lo N q ord a b]

#print axioms XuGap.SeaChiral.low_divided

end XuGap.SeaChiral
