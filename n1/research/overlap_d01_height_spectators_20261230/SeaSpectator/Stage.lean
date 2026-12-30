import SeaSpectator.Price

/-! Local operator formulas on the active region give measurable outputs. On the other region every coefficient vanishes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}

def output (s : ActualU1ResidualStage) (p : ℝ → ℝ) (f w : Family s) :=
  packet (support s) (chargeAt s f w) (fun t => (p t.2 : ℂ))

include hs in
theorem output_borel {p : ℝ → ℝ}
    (hp : ∀ U : Field s, Active s.reference.beta U s.mass → usable U p)
    (hf : Continuous f) (hw : Continuous w) :
    Measurable (output s p f w) := by
  let E := {U : Field s | sea s U ≠ 0}
  have he : MeasurableSet E :=
    (isOpen_ne_fun (sea_continuous s) continuous_const).measurableSet
  have hc : ContinuousOn (output s p f w) E := by
    intro U hu
    have ha := sea_active s hs hu
    obtain ⟨A,hA,hpA⟩ := hp U ha
    have e : output s p f w =
        fun V => -(sea s V : ℂ) * line (A V * center V s.mass) (f V) (w V) :=
      funext (fun V => evaluated hs f w V (hpA V))
    rw [e]
    exact (((Complex.continuous_ofReal.comp (sea_continuous s)).neg.continuousAt).mul
      (line_at (hA.mul (center_at ha)) hf.continuousAt hw.continuousAt)).continuousWithinAt
  have h0 : ContinuousOn (output s p f w) Eᶜ := by
    have hh : ContinuousOn (fun _ : Field s => (0:ℂ)) Eᶜ := continuousOn_const
    refine hh.congr ?_
    intro U hu
    have hz : sea s U = 0 := not_ne_iff.mp hu
    simp [output,packet,charge_formula hs,hz]
  simpa using hc.measurable_piecewise h0 he

include hs in
theorem output_rows (p : ℝ → ℝ) (U : Field s) :
    Continuous (fun x : Row s.reference.geometry.n × Row s.reference.geometry.n =>
      output s p (fun _ => x.1) (fun _ => x.2) U) := by
  unfold output packet
  apply continuous_finset_sum
  intro c _
  simp only [charge_formula hs,piece]
  exact continuous_const.mul (continuous_const.mul (line_rows _))

#print axioms XuGap.SeaSpectator.output
#print axioms XuGap.SeaSpectator.output_borel
#print axioms XuGap.SeaSpectator.output_rows

end XuGap.SeaSpectator
