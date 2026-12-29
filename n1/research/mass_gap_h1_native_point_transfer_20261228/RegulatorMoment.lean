import D4Bridge.RegulatorLaw

/-! Uniform control for each fixed row passes to its extended nonnegative coordinate. Truncation occurs after taking the same joint law for all rows. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [T2Space X] in
theorem compact_moment {a : ℕ → Ω → X} {L : Filter ℕ} [L.NeBot] {ν : FiniteMeasure X}
    (ma : ∀ k, Measurable (a k))
    (conv : Tendsto (fun k => pushFinite μ (a k)) L (𝓝 ν))
    {w : X → ℝ≥0∞} (hw : Continuous w) {C : ℝ≥0∞}
    (budget : ∀ᶠ k in L, (∫⁻ x, w (a k x) ∂μ) ≤ C) :
    (∫⁻ z, w z ∂(ν : Measure X)) ≤ C := by
  let d : ℕ → X → ℝ≥0∞ := fun i z => min (i:ℝ≥0∞) (w z)
  have hd (i : ℕ) : Continuous (d i) := continuous_const.min hw
  have hm : Monotone d := fun _ _ h z => min_le_min_right _ (Nat.cast_le.mpr h)
  have hdw : w = fun z => ⨆ i, d i z := by
    funext z
    simp only [d,← iSup_inf_eq,ENNReal.iSup_natCast,top_inf_eq]
  conv_lhs => arg 2; rw [hdw]
  rw [lintegral_iSup (fun i => (hd i).measurable) hm]
  refine iSup_le fun i => ?_
  have fin (z : X) : d i z ≠ ∞ :=
    (lt_of_le_of_lt (min_le_left _ _) (ENNReal.natCast_lt_top i)).ne
  have co : Continuous (fun z => (d i z).toReal) :=
    continuous_iff_continuousAt.mpr fun z =>
      (ENNReal.tendsto_toReal (fin z)).comp ((hd i).tendsto z)
  let f := BoundedContinuousFunction.mkOfCompact
    (⟨fun z => (d i z).toReal,co⟩ : ContinuousMap X ℝ)
  have eq (m : Measure X) [IsFiniteMeasure m] :
      ENNReal.ofReal (∫ z, f z ∂m) = ∫⁻ z, d i z ∂m := by
    change ENNReal.ofReal (∫ z, (d i z).toReal ∂m) = _
    rw [ofReal_integral_eq_lintegral_ofReal
      (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun z => ENNReal.ofReal_toReal (fin z)
  rw [← eq]
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv f)) ?_
  filter_upwards [budget] with k hk
  change ENNReal.ofReal (∫ z, f z ∂μ.map (a k)) ≤ C
  rw [eq, lintegral_map (hd i).measurable (ma k)]
  exact le_trans (lintegral_mono fun x => min_le_right _ (w (a k x))) hk

#print axioms XuGap.NativeSchwartz.compact_moment
end XuGap.NativeSchwartz
