import D4Bridge.RegulatorLaw

/-! The law keeps every time-independent observation exactly and lies on each closed constraint that holds on a tail. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {a : ℕ → Ω → X} {L : Filter ℕ} [L.NeBot] {ν : FiniteMeasure X}

omit [HasOuterApproxClosed X] in
theorem frozen_coordinate (ma : ∀ k, Measurable (a k))
    (conv : Tendsto (fun k => pushFinite μ (a k)) L (𝓝 ν))
    {p : X → Y} (hp : Continuous p) {h : Ω → Y} (same : ∀ k, p ∘ a k = h) :
    (ν : Measure X).map p = μ.map h := by
  have m := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ conv hp
  have eq (k : ℕ) : (pushFinite μ (a k)).map p = pushFinite μ h := by
    apply Subtype.ext
    change (μ.map (a k)).map p = μ.map h
    rw [Measure.map_map hp.measurable (ma k),same k]
  have t : ν.map p = pushFinite μ h := tendsto_nhds_unique
    (m.congr' (Eventually.of_forall eq)) tendsto_const_nhds
  exact congrArg (fun b : FiniteMeasure Y => (b : Measure Y)) t

theorem closed_tail (ma : ∀ k, Measurable (a k))
    (conv : Tendsto (fun k => pushFinite μ (a k)) L (𝓝 ν))
    (mass : (ν : Measure X) univ = μ univ)
    {C : Set X} (hc : IsClosed C) (good : ∀ᶠ k in L, ∀ x, a k x ∈ C) :
    ∀ᵐ z ∂(ν : Measure X), z ∈ C := by
  have hh : ∀ᶠ k in L, μ univ ≤ (pushFinite μ (a k) : Measure X) C := by
    filter_upwards [good] with k hk
    change μ univ ≤ μ.map (a k) C
    rw [Measure.map_apply (ma k) hc.measurableSet]
    exact measure_mono fun x _ => hk x
  have hle := (le_limsup_of_frequently_le hh.frequently).trans
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto conv hc)
  rw [ae_iff]
  change (ν : Measure X) Cᶜ = 0
  rw [measure_compl hc.measurableSet (measure_ne_top _ _),mass,tsub_eq_zero_of_le hle]

#print axioms XuGap.NativeSchwartz.frozen_coordinate
#print axioms XuGap.NativeSchwartz.closed_tail
end XuGap.NativeSchwartz
