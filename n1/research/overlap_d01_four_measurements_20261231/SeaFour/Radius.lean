import SeaFour.Reserve

/-! Extract the square roots of the two costs directly from the one real Pfaffian. -/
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
def radius (c m : ℝ) := Real.sqrt (SeaRows.cost m c)

def rim (c : ℝ) := Real.sqrt (1-c^2)

theorem radius_pos (ax : Active β U x) (c : ℝ) : 0 < radius c x :=
  Real.sqrt_pos.mpr (cost_pos ax _)

theorem radius_cont (c : ℝ) : Continuous (radius c) := by
  unfold radius SeaRows.cost
  fun_prop

theorem radius_sq (ax : Active β U x) (c : ℝ) :
    radius c x ^ 2 = SeaRows.cost x c := Real.sq_sqrt (cost_pos ax c).le

include a hc in
theorem rim_sq : rim c ^ 2 = 1-c^2 := Real.sq_sqrt (sub_nonneg.mpr (gap_to_one a hc))

include a hc in
theorem radius_le_one (hx : x ∈ Set.Icc (0:ℝ) 1) : radius c x ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  have h := gap_to_one a hc
  rw [cost_eq,level]
  exact ⟨zero_le_one, by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2 (n:=2)))]⟩

include hc hd in
theorem reserve_eq (ax : Active β U x) (ok : Available U c d) (px : 0 ≤ (vacuum U x).re) :
    reserve U c d x * (radius c x * radius d x) = (vacuum U x).re := by
  have h := mul_nonneg (reserve_nonneg U c d x)
    (mul_nonneg (radius_pos ax c).le (radius_pos ax d).le)
  have v : (reserve U c d x * (radius c x * radius d x)) ^ 4 = (vacuum U x).re ^ 4 := by
    rw [factorization ax.1 hc hd ok, mul_pow, mul_pow,show 4 = 2 * 2 from rfl,
       pow_mul (radius c x), pow_mul (radius d x),radius_sq ax,radius_sq ax]
  exact (pow_left_inj₀ h px (by decide : (4:ℕ) ≠ 0)).mp v

#print axioms XuGap.SeaFour.radius
#print axioms XuGap.SeaFour.rim
#print axioms XuGap.SeaFour.radius_pos
#print axioms XuGap.SeaFour.radius_cont
#print axioms XuGap.SeaFour.radius_sq
#print axioms XuGap.SeaFour.rim_sq
#print axioms XuGap.SeaFour.radius_le_one
#print axioms XuGap.SeaFour.reserve_eq

end XuGap.SeaFour
