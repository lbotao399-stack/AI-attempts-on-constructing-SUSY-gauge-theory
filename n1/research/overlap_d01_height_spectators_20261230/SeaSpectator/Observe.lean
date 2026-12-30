import SeaSpectator.Stage

/-! The moving scalar measure is Borel for Borel input rows, even when the charged support changes cardinality. -/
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

include hs in
theorem scalar_read {p : ℝ → ℝ}
    (hp : ∀ U : Field s, Active s.reference.beta U s.mass → usable U p)
    (hf : Measurable f) (hw : Measurable w) :
    reads (support s) (chargeAt s f w) (fun t => (p t.2 : ℂ)) := by
  let op (x : Row s.reference.geometry.n × Row s.reference.geometry.n) :=
    output s p (fun _ => x.1) (fun _ => x.2)
  have he : output s p f w = fun U => op (f U,w U) U := by
    funext U
    unfold op output packet
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold chargeAt
    rfl
  change Measurable (output s p f w)
  rw [he]
  refine compose_rows op (output_rows hs p) ?_ hf hw
  intro x
  exact output_borel hs hp (f:=fun _ => x.1) (w:=fun _ => x.2)
    continuous_const continuous_const

include hs in
theorem read_rays (hf : Measurable f) (hw : Measurable w) (b : ℝ) :
    reads (support s) (chargeAt s f w) (fun t => if t.2 < b then 1 else 0) := by
  by_cases hb : 0 < b
  · refine read_limit (v:=fun j t => (probe b j t.2 : ℂ))
      (fun j => scalar_read hs (fun U h => probe_test h b j) hf hw) ?_
    intro U c hc hne
    have ha := sea_active s hs (U:=U) (by
      intro hz
      exact hne (by simp [charge_formula hs,hz]))
    have hlim := threshold hb (height_nonneg hc) (height_unit ha hc)
    simpa only [Function.comp_def,apply_ite,Complex.ofReal_one,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp hlim
  · refine read_limit (v:=fun _ _ => 0) (fun _ => read_zero _ _) ?_
    intro U c hc _
    have he : ¬ c < b := not_lt.mpr ((le_of_not_gt hb).trans (height_nonneg hc))
    simp only [he, if_false]
    exact tendsto_const_nhds

include hs in
theorem actual_chart (hf : Measurable f) (hw : Measurable w) :
    chart (support s) (chargeAt s f w) := by
  refine ⟨?_,read_rays hs hf hw⟩
  simpa only [Complex.ofReal_one] using
    scalar_read hs (p:=fun _ => 1) (fun U _ => fixed U 1) hf hw

#print axioms XuGap.SeaSpectator.scalar_read
#print axioms XuGap.SeaSpectator.read_rays
#print axioms XuGap.SeaSpectator.actual_chart

end XuGap.SeaSpectator
