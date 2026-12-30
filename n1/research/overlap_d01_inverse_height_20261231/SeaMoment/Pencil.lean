import SeaMoment.Compression

/-! The Wilson diagonal and the four directions bound the polar trace locally in height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

def discount (c : ℝ) : ℝ := max (1/7) (1 - 3 / 2 * c^2)

theorem discount_pos (c : ℝ) : 0 < discount c :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem discount_mono {b c : ℝ} (h : c^2 ≤ b^2) : discount b ≤ discount c :=
  max_le_max le_rfl (by linarith)

theorem discount_measurable : Measurable discount := by unfold discount; fun_prop

theorem pencil_bound (adm : gaugeDensity β U ≠ 0) (c q : ℝ) :
    (2*q + 6 - 12*c^2) * magnitude U c ≤ (q^2 + 7) * count U c := by
  let E := heightProjection U c
  have e : square (wilsonX U * E) = square (absoluteH U * E) := by
    rw [← rotor_product adm,mul_assoc,square_unitary _ _ (rotor_isometry adm)]
  have h := hopping_size U E
  rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num,shift_square,e,compressed adm,projected_size] at h
  have k := square_nonneg (absoluteH U * E - (q:ℂ) • E)
  rw [shift_square,projection_product,projected_size] at k
  unfold magnitude at h ⊢
  linarith only [k,h]

theorem discounted_magnitude (adm : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) :
    discount c * magnitude U c ≤ count U c := by
  have a : Active β U 1 := ⟨adm,one_pos,le_rfl⟩
  have e : c^2 ≤ 1 := by nlinarith [height_unit a hc,height_nonneg hc]
  rw [discount,max_mul_of_nonneg _ _ (magnitude_nonneg adm c)]
  refine max_le ?_ ?_
  · linarith only [pencil_bound adm c 7,
      mul_le_mul_of_nonneg_right e (magnitude_nonneg adm c)]
  · linarith only [pencil_bound adm c 1]

#print axioms XuGap.SeaMoment.discount
#print axioms XuGap.SeaMoment.discount_pos
#print axioms XuGap.SeaMoment.discount_mono
#print axioms XuGap.SeaMoment.discount_measurable
#print axioms XuGap.SeaMoment.pencil_bound
#print axioms XuGap.SeaMoment.discounted_magnitude

end XuGap.SeaMoment
