import SeaRecords.Partners
import SeaRecords.Equivalence

/-! The constant test reads the unmodified two-row word, before specializing either row. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {m l : MeasurableSpace (Field s × ℝ)}
open ActualU2GaugeMass

include hs in
theorem value_const (f w : Family s) (z : ℂ) :
    value s f w (fun _ => z) =
      z * s.read 2 (fun U => fields U (f U) (w U)) := by
  have hz : (s.Z.re : ℂ) = s.Z := by
    exact Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  unfold value ActualU1ResidualStage.read ActualU1ResidualStage.num numerator links
  rw [hz,← mul_div_assoc,← integral_const_mul]
  apply congrArg (· / s.Z)
  apply integral_congr_ae
  filter_upwards with U
  change (∑ c ∈ spectrumRows U, z * ((gaugeDensity s.reference.beta U : ℂ) *
    sliced U s.mass (f U) (w U) c)) = _
  rw [← Finset.mul_sum,← Finset.mul_sum]
  by_cases he : gaugeDensity s.reference.beta U = 0
  · simp [he]
  rw [sum_slice (stage_active s hs he)]

include hs in
theorem already_visible (hf : Controlled s f A) (hw : Controlled s w B)
    (hm : m ≤ full s) :
    ‖s.read 2 (fun U => fields U (f U) (w U))‖ ≤ best s f w m := by
  apply (restricted_optimum hs hf hw hm).2
  refine ⟨fun _ => 1,measurable_const,fun _ => (norm_one (α:=ℂ)).le,?_⟩
  rw [value_const hs,one_mul]

include hs in
theorem price_floor (hf : Controlled s f A) (hm : m ≤ full s) :
    budget s f ≤ best s f (pairedFamily s f) m := by
  rw [← actual hs hf]
  apply le_trans _ (already_visible hs hf (paired_control hf) hm)
  exact (neg_le_abs _).trans (Complex.abs_re_le_norm (physical s f f))

#print axioms XuGap.SeaRecords.value_const
#print axioms XuGap.SeaRecords.already_visible
#print axioms XuGap.SeaRecords.price_floor

end XuGap.SeaRecords
