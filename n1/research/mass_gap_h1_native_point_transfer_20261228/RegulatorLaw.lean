import D4Bridge.RegulatorFunctional

/-! Realize a simultaneous cluster law on the compact observation space by the positive integral functional. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
def pushFinite (a : Ω → X) : FiniteMeasure X := ⟨μ.map a, inferInstance⟩

theorem compact_regulator_law (a : ℕ → Ω → X) (ma : ∀ k, Measurable (a k)) :
    ∃ (L : Filter ℕ) (_ : L.NeBot) (ν : FiniteMeasure X),
      L ≤ atTop ∧ Tendsto (fun k => pushFinite μ (a k)) L (𝓝 ν) := by
  obtain ⟨s,hs⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨f,hf,lim⟩ := limit_functional μ s a ma
  have hfin : IsFiniteMeasure (RealRMK.rieszMeasure hf) := by
    unfold RealRMK.rieszMeasure
    infer_instance
  refine ⟨s,inferInstance,⟨RealRMK.rieszMeasure hf,hfin⟩,hs,?_⟩
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let h : CompactlySupportedContinuousMap X ℝ :=
    ⟨⟨g,g.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  change Tendsto (fun k => ∫ z, h z ∂μ.map (a k)) _ (𝓝 (∫ z, h z ∂RealRMK.rieszMeasure hf))
  rw [RealRMK.integral_rieszMeasure hf]
  exact lim h

#print axioms XuGap.NativeSchwartz.pushFinite
#print axioms XuGap.NativeSchwartz.compact_regulator_law
end XuGap.NativeSchwartz
