import SeaMeasured.Unscaled

/-! No inverse is evaluated at zero, including on the kernel stratum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
open SeaChiral
variable (r : FixedRegulator) (f k : Row r.geometry.n) (U : r.gaugeConfig) (c : ℝ) {m : ℝ}
theorem original_cont : Continuous (originalWord r f k U c) :=
  continuous_const.mul (continuous_deg (word_deg U 2 ![f ᵥ* heightProjection U c,partnerRow k]))

theorem restored_cont :
    Continuous (physical r U (fun x => value r f k U x c) (-contactAt U f k c)) := by
  have a := value_cont r f k U c
  have b := density_cont r U
  unfold physical scaledAt traceAt
  exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id')).mul a |>.add
    ((Complex.continuous_ofReal.comp b).mul continuous_const)

theorem at_zero :
    originalWord r f k U c 0 =
      physical r U (fun x => value r f k U x c) (-contactAt U f k c) 0 := by
  have a := ((original_cont r f k U c).tendsto 0).comp grid_limit
  have b := ((restored_cont r f k U c).tendsto 0).comp grid_limit
  exact tendsto_nhds_unique (a.congr' (Eventually.of_forall fun j =>
    at_mass r f k U c (grid_pos j) (grid_le j))) b

theorem restored (hm : 0 ≤ m) (hu : m ≤ 1) :
    originalWord r f k U c m =
      physical r U (fun x => value r f k U x c) (-contactAt U f k c) m := by
  rcases hm.eq_or_lt with e|a
  · subst m
    exact at_zero r f k U c
  exact at_mass r f k U c a hu

#print axioms XuGap.SeaMeasured.original_cont
#print axioms XuGap.SeaMeasured.restored_cont
#print axioms XuGap.SeaMeasured.at_zero
#print axioms XuGap.SeaMeasured.restored

end XuGap.SeaMeasured
