import SeaFrames.Leaks

/-! A localized phase record attains precisely the variation on its visible set if the other points are unchanged by a separating twist. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {i j t : Label s.reference.geometry.n}

include hs in
theorem masked_value (hf : Controlled s f A) (hw : Controlled s w B)
    {E : Set (Field s × ℝ)} (he : MeasurableSet E) :
    value s f w (E.indicator (maximizing s f w)) =
      ((SeaRecords.variation s f w).real E : ℂ) := by
  have hq := (maximum_meas hs hf.meas hw.meas).indicator he
  have hb : ∀ p, ‖E.indicator (maximizing s f w) p‖ ≤ 1 := by
    intro p
    by_cases h : p ∈ E <;> simp [h,maximum_norm]
  have e : (fun p => E.indicator (maximizing s f w) p * direction s f w p) =
      E.indicator (fun _ => (1:ℂ)) := by
    funext p
    by_cases h : p ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, direction, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, maximum_norm]
      norm_num
    · simp [h]
  rw [represent hs hf hw hq hb, e, integral_indicator he, setIntegral_const,
    Complex.real_smul, mul_one]

include hs in
theorem sharp_outside (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted i f) (wj : Rooted j w)
    (hi : tone t i = -1) (hj : tone t j = 1)
    {E : Set (Field s × ℝ)} (he : MeasurableSet E)
    (he' : ∀ p, p ∉ E → shiftPoint (twist t) p ∉ E) :
    best s f (pairedFamily s w)
      (MeasurableSpace.comap (E.indicator (maximizing s f (pairedFamily s w))) inferInstance) =
      (SeaRecords.variation s f (pairedFamily s w)).real E := by
  have hw' := paired_control hw
  have hq := (maximum_meas hs hf.meas hw'.meas).indicator he
  refine le_antisymm (outside_record hs hf hw fi wj hi hj hq he ?_) ?_
  · intro p hp
    simp [hp, he' p hp]
  · apply (restricted_optimum hs hf hw' hq.comap_le).2
    refine ⟨E.indicator (maximizing s f (pairedFamily s w)), Measurable.of_comap_le le_rfl, ?_, ?_⟩
    · intro p
      by_cases h : p ∈ E <;> simp [h,maximum_norm]
    · rw [masked_value hs hf hw' he, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]

#print axioms XuGap.SeaFrames.masked_value
#print axioms XuGap.SeaFrames.sharp_outside

end XuGap.SeaFrames
