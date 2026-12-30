import SeaIsotropy.Alternating

/-! Before averaging only equal labels cancel. Independent local colour flips handle distinct labels under the integral. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {j k : Slot s.reference.geometry.n}

include hs in
theorem same_label (p : (j.1,j.2.2) = (k.1,k.2.2)) (h : j ≠ k) :
    balanced s (readRow s j) (readRow s k) = 0 := by
  have hz : conj s.Z = s.Z := by apply Complex.ext <;> simp [stage_real]
  rw [balanced,mixed,mixed,Complex.star_def,map_div₀,hz,← integral_conj,← add_div]
  suffices (∫ U, SeaRoots.weight s (readRow s j) (readRow s k) U ∂links s) =
      -(∫ U, conj (SeaRoots.weight s (readRow s k) (readRow s j) U) ∂links s) by
    rw [this,neg_add_cancel,zero_div,zero_div]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with U
  unfold SeaRoots.weight readRow
  by_cases hu : sea s U = 0
  · simp [hu]
  rw [map_mul,Complex.conj_ofReal,← mul_neg]
  exact congrArg ((sea s U:ℂ) * ·) (eq_neg_of_add_eq_zero_left
    (local_cancel (sea_active s hs hu) p h))

include hs in
theorem different_slots (h : j ≠ k) :
    balanced s (readRow s j) (readRow s k) = 0 := by
  by_cases p : (j.1,j.2.2) = (k.1,k.2.2)
  · exact same_label hs p h
  have ex : mixed s (readRow s j) (readRow s k) = 0 :=
    crossed hs p (unit_root j) (unit_root k)
  have ey : mixed s (readRow s k) (readRow s j) = 0 :=
    crossed hs (Ne.symm p) (unit_root k) (unit_root j)
  rw [balanced,ex,ey,star_zero,zero_add,zero_div]

#print axioms XuGap.SeaIsotropy.same_label
#print axioms XuGap.SeaIsotropy.different_slots

end XuGap.SeaIsotropy
