import SeaTrim.Head

/-! Orthogonality is tested after the native height projection on the dual rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
variable (H R : ι → Row n)

def ray (U : Config n) (c : ℝ) (f : Row n) :=
  act (heightProjection U c) (SeaRows.dual f)

def perpendicular (U : Config n) : Prop :=
  ∀ i ∈ I, ∀ c ∈ spectrumRows U, ⟪ray U c (H i),ray U c (R i)⟫_ℂ = 0

theorem ray_warp (c : ℝ) (z : ℂ) (i : ι) :
    ray U c (warp H R z i) = star z • ray U c (H i) + ray U c (R i) := by
  have e : SeaRows.dual (warp H R z i) = star z • SeaRows.dual (H i) + SeaRows.dual (R i) := by
    ext j
    change star (z * H i j + R i j) = star z * star (H i j) + star (R i j)
    rw [star_add,star_mul,mul_comm]
  simp only [ray,e,map_add,map_smul]

theorem area_warp (h : perpendicular I H R U) (c : ℝ) (hc : c ∈ spectrumRows U) (z : ℂ) :
    area I (warp H R z) U c = ‖z‖^2 * area I H U c + area I R U c := by
  unfold area
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖ray U c (warp H R z i)‖^2 = ‖z‖^2 * ‖ray U c (H i)‖^2 + ‖ray U c (R i)‖^2
  rw [ray_warp,norm_add_sq (𝕜:=ℂ),inner_smul_left,h i hi c hc,mul_zero,
    map_zero,mul_zero,add_zero,norm_smul,norm_star,mul_pow]

#print axioms XuGap.SeaTrim.ray
#print axioms XuGap.SeaTrim.perpendicular
#print axioms XuGap.SeaTrim.ray_warp
#print axioms XuGap.SeaTrim.area_warp

end XuGap.SeaTrim
