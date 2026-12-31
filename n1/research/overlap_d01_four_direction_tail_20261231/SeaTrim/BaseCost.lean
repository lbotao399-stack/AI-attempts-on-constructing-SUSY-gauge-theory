import SeaTrim.AnyProfile

/-! The same unsigned ceiling controls any retained band, including the full roster. -/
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
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)

include ht hu in
theorem cap_band (b : ℝ) (s : ℕ) :
    centerTab r U I F t b d s ≤ density r t U * matchCount d * action r I F U t ^ d := by
  have z := center_bound_all r U I F ht hu (b:=1) zero_lt_one
    (D:=massSq r I F) le_rfl d 0
  simp only [SeaRoster.allowance,Nat.choose_zero_right,Nat.cast_one,mul_one,pow_zero,
    Nat.sub_zero,← mul_assoc] at z
  refine le_trans ?_ z
  rw [centerTab,centerTab,band_all]
  apply mul_le_mul_of_nonneg_left _ (density_nn r U ht hu)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  exact fun _ _ _ => majorant_nn (fun _ _ => onlyCenter_nn I F t) d (fun _ : Fin (2*d) => ()) _

include ht hu in
theorem complete_bound (P : Selection r U I F d) (b : ℝ) (s : ℕ) :
    PathBound t (density r t U * matchCount d * action r I F U t ^ d) (turns d)
      (totalK r U I F P b s) :=
  inflate (any_band r U I F ht hu P b s) (cap_band r U I F ht hu b s)

#print axioms XuGap.SeaTrim.cap_band
#print axioms XuGap.SeaTrim.complete_bound

end XuGap.SeaTrim
