import SeaFour.Monotone
import SeaFour.Length

/-! The normalized propagator stays in the unit ball and has length at most twice the component budget. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
variable (f k : Row n) (ax : Active β U x)
include a hc
theorem turn_path (ht : 0 ≤ t) (hu : t ≤ 1) :
    PathBound t (rim c * gain U f k c) 2 (turn U f k c) := by
  have b := negative_path (v:=across c) ht (fun x _ => across_nn hc x)
    (fun _ hx _ _ e => across_falls a hc hx.1 e) (across_le a hc 0)
  have p := positive_path (v:=along c) ht (fun _ hx => along_nn _ hx.1)
    (fun _ hx _ _ e => along_rises a hc hx.1 e) (along_le a hc t)
  have e : ‖(rim c : ℂ) * contactAt U f k c‖ ≤ rim c * gain U f k c := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rim_nn _)]
    exact mul_le_mul_of_nonneg_left (contact_bound U f k c) (rim_nn _)
  have j := sum_path (prod_path b (multiplier _ (transverse_bound a hc f k) t))
    (prod_path p (multiplier _ e t)) le_rfl le_rfl
  refine ⟨mul_nonneg (rim_nn _) (gain_nn U f k _),by norm_num,
    fun _ h => turn_bound a hc f k ⟨h.1,h.2.trans hu⟩,?_⟩
  intro n q s u v
  exact (j.walk n q s u v).trans (le_of_eq (by ring))

theorem radial_path (ht : 0 ≤ t) :
    PathBound t (radius c t) 1 (fun m => (radius c m:ℂ)) :=
  positive_path (v:=radius c) ht (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hx _ _ e => radius_rise a hc hx.1 e) le_rfl

#print axioms XuGap.SeaFour.turn_path
#print axioms XuGap.SeaFour.radial_path

end XuGap.SeaFour
