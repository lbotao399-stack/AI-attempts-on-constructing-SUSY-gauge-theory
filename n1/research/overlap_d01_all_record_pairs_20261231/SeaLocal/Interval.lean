import SeaLocal.Rate

/-! Move both endpoints inside the comparison interval. Take the full-record supremum before the cutoff limit. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {τ K w x : ℝ} (hu : probeMass r τ ≤ 1)
    (hb : Budget r (probeMass r τ) (costAt K w τ))
    (hx : 0 ≤ x) (h : x ≤ probeMass r τ / 2)

theorem triangle (r : FixedRegulator) (j k : Slot r.geometry.n) (x z t : ℝ) :
    fullChange r j k x z ≤ fullChange r j k x t + fullChange r j k z t := by
  let q := selectChange r j k x z
  have a := select_ok r j k x z
  have b : ‖response r j k z q - response r j k x q‖ = fullChange r j k x z := by
    unfold q
    rw [change_read,Complex.norm_real,Real.norm_of_nonneg (fullChange_nn _ _ _ _ _)]
  rw [← b, show response r j k z q - response r j k x q =
    (response r j k t q - response r j k x q) - (response r j k t q - response r j k z q) by abel]
  exact (norm_sub_le _ _).trans (add_le_add
    (test_change r j k x t a.1 (fun p => (a.2 p).le))
    (test_change r j k z t a.1 (fun p => (a.2 p).le)))

include hu hb hx h in
theorem interval (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ))
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ probeMass r τ/2) :
    fullChange r j k x z / SeaZero.volume r 0 ≤
    2 * (K * Real.exp (-τ) / (periodOf r)^2) := by
  apply (div_le_div_of_nonneg_right (triangle r j k x z (probeMass r τ/2)) (volume_pos r).le).trans
  rw [add_div,two_mul]
  exact add_le_add (exponential_change r j k hu hb hx h hK hw)
    (exponential_change r j k hu hb hz hz' hK hw)

#print axioms XuGap.SeaLocal.triangle
#print axioms XuGap.SeaLocal.interval

end XuGap.SeaLocal
