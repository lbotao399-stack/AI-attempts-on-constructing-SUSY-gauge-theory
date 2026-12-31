import SeaRatio.Mean

/-! The absolute response budget from both Wilson moments. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open ActualU1AdmittedPolarityU01
variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} (adm : gaugeDensity β U ≠ 0)

def envelope (U : Config n) (c : ℝ) := 4 * (1-c^2) * magnitude U c

def ceiling : ℝ := (Real.sqrt 13 - 3) / 4

theorem ceiling_pos : 0 < ceiling := by
  unfold ceiling
  nlinarith [Real.sqrt_nonneg 13,Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)]

theorem ceiling_small : ceiling < 19/125 := by
  unfold ceiling
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)]

theorem envelope_projection (U : Config n) (c : ℝ) :
    envelope U c = (Matrix.trace ((absoluteH U * ((4:ℂ) • (1 - inverseEnergy U))) *
      heightProjection U c)).re := by
  rw [mul_assoc,smul_mul_assoc,sub_mul,one_mul,height_energy]
  have e (A : Op n) :
      (4:ℂ) • (A - ((c^2:ℝ):ℂ) • A) = ((4 * (1-c^2):ℝ):ℂ) • A := by
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,Complex.ofReal_one]
    module
  rw [e,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]
  rfl

include adm

theorem envelope_sum :
    ∑ c ∈ spectrumRows U, envelope U c =
      2 * ((Matrix.trace (absoluteH U)).re - (Matrix.trace (wilsonX U)).re) := by
  simp only [envelope_projection]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,spectral_partition,mul_one,
    envelope_trace adm]

theorem envelope_pos {c : ℝ} (hc : c ∈ spectrumRows U) : 0 ≤ envelope U c := by
  have a : Active β U 1 := ⟨adm,by norm_num,le_rfl⟩
  exact (response_nonneg a hc).trans (response_bounds a hc).2

theorem envelope_cap (hn : 2 ≤ n) (W : Set ℝ) :
    ∑ c ∈ inWindow U W, envelope U c ≤
      8 * (Fintype.card (Slot n) : ℝ) * ceiling := by
  have e := Finset.sum_le_sum_of_subset_of_nonneg
    (show inWindow U W ⊆ spectrumRows U from Finset.filter_subset _ _)
    (fun c hc _ => envelope_pos adm hc)
  rw [envelope_sum adm,wilson_trace hn] at e
  unfold ceiling
  linarith only [e,abs_trace_bound adm hn]

#print axioms XuGap.SeaRatio.envelope
#print axioms XuGap.SeaRatio.ceiling
#print axioms XuGap.SeaRatio.ceiling_pos
#print axioms XuGap.SeaRatio.ceiling_small
#print axioms XuGap.SeaRatio.envelope_projection
#print axioms XuGap.SeaRatio.envelope_sum
#print axioms XuGap.SeaRatio.envelope_pos
#print axioms XuGap.SeaRatio.envelope_cap

end XuGap.SeaRatio
