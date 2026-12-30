import SeaLocal.Threshold

/-! Common original units. The zero value is the previously defined actual ordered observable. -/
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

def original (m : ℝ) (q : Spectator (bare r)) :=
  response r j k m q / (SeaZero.volume r 0 : ℂ)

theorem at_bare (q : Spectator (bare r)) :
    original r j k 0 q =
    value (bare r) (readRow (bare r) j) (pairedFamily (bare r) (readRow (bare r) k)) q :=
  score_bare r _ _ _

theorem at_tuned {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) (q : Spectator (bare r)) :
    original r j k m q =
      ((SeaZero.volume r m / SeaZero.volume r 0 : ℝ) : ℂ) *
      value (tuned r m hm hu) (readRow (bare r) j)
        (pairedFamily (bare r) (readRow (bare r) k)) q := by
  have v : (SeaZero.volume r m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalizer r hm hu).ne'
  rw [value,tuned_volume,Complex.ofReal_div]
  change _ = _ * (response r j k (tuned r m hm hu).mass q / (SeaZero.volume r m : ℂ))
  rw [mass_eq,original,div_mul_div_comm,mul_comm (SeaZero.volume r m : ℂ),mul_div_mul_right _ _ v]

theorem common_norm (m : ℝ) (q : Spectator (bare r)) :
    ‖original r j k m q‖ = ‖response r j k m q‖ / SeaZero.volume r 0 := by
  rw [original,norm_div,Complex.norm_real,Real.norm_of_nonneg (volume_pos r).le]

theorem common_difference (m t : ℝ) (q : Spectator (bare r)) :
    ‖original r j k t q - original r j k m q‖ =
    ‖response r j k t q - response r j k m q‖ / SeaZero.volume r 0 := by
  rw [original,original,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (volume_pos r).le]

#print axioms XuGap.SeaLocal.original
#print axioms XuGap.SeaLocal.at_bare
#print axioms XuGap.SeaLocal.at_tuned
#print axioms XuGap.SeaLocal.common_norm
#print axioms XuGap.SeaLocal.common_difference

end XuGap.SeaLocal
