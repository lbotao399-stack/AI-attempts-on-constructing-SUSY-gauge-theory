import XuGap.VacuumSection

/-!
# A single spectral density for all positive vacuum cutoffs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

omit [InnerProductSpace ℂ Y] in
theorem measurable_by_index {P : Type} [MeasurableSpace P] {n : P → ℕ}
    (hn : Measurable n) (g : ℕ → P → Y) (h : ∀ j, StronglyMeasurable (g j)) :
    StronglyMeasurable fun x => g (n x) x := by
  let f (j : ℕ) := {x | n x = j}.indicator (g j)
  have hf (j : ℕ) : StronglyMeasurable (f j) :=
    (h j).indicator (hn (measurableSet_singleton j))
  apply stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
    (f := fun m x => ∑ j ∈ Finset.range m, f j x)
  · intro m
    exact (Finset.range m).stronglyMeasurable_sum (fun j _ => hf j)
  · rw [tendsto_pi_nhds]
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (n x)] with m hm
    rw [Finset.sum_eq_single_of_mem (n x) (Finset.mem_range.mpr hm)]
    · simp [f,Set.indicator]
    · intro j _ hj
      simp [f,Set.indicator,Ne.symm hj]

variable (C : MultipletChart Z F) (D : SpectralCoordinates J μ Y C.vacuumScope)

theorem MultipletChart.amplitude_measurable (v : V) :
    StronglyMeasurable fun k => C.amplitude D k v :=
  measurable_by_index (n := fun k : Momentum => ⌈k 0⌉₊)
    ((show Monotone (Nat.ceil : ℝ → ℕ) from fun _ _ h => Nat.ceil_mono h).measurable.comp
      (show Continuous (fun k : Momentum => k 0) by fun_prop).measurable)
    (fun j k => D.eval k (C.vacuumVector j v)) (fun j => D.meas _ (C.mem_scope (Nat.cast_nonneg j) v))

def MultipletChart.density (v : V) :=
  spectralDensity μ (fun k => ‖C.amplitude D k v‖^2)

theorem MultipletChart.spectral_measure {e : ℝ} (he : 0 ≤ e) (v : V) :
    J.vectorMeasure (C.vacuumVector e v) = (C.density D v).restrict (forwardCut e) := by
  rw [D.norm _ (C.mem_scope he v),density,spectralDensity,spectralDensity,restrict_withDensity
    (forwardCut_measurable e),← withDensity_indicator (forwardCut_measurable e)]
  apply withDensity_congr_ae
  filter_upwards [C.band_indicator D he v] with k h
  by_cases hk : k ∈ forwardCut e <;> simp [Set.indicator,h,hk]

theorem MultipletChart.density_forward (v : V) :
    ∀ᵐ k ∂μ, 0 ≤ k 0 ∧ 0 ≤ massPolynomial k ∨ C.amplitude D k v = 0 := by
  have he := ae_all_iff.mpr (fun n : ℕ => C.band_indicator D (Nat.cast_nonneg n) v)
  filter_upwards [he] with k h
  let n := ⌈k 0⌉₊
  by_cases ha : k ∈ forwardCut n
  · exact Or.inl ⟨ha.1,ha.2.2⟩
  · exact Or.inr ((h n).trans (if_neg ha))

#print axioms XuGap.measurable_by_index
#print axioms XuGap.MultipletChart.amplitude_measurable
#print axioms XuGap.MultipletChart.spectral_measure
#print axioms XuGap.MultipletChart.density_forward

end XuGap
