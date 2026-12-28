import XuGap.ChartResolution

/-!
# Recovering the global two-point measure from bounded energy vectors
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

def energyBelow (e : ℝ) : Set Momentum := {k | k 0 ≤ e}

theorem energyBelow_measurable (e : ℝ) : MeasurableSet (energyBelow e) :=
  (isClosed_le (show Continuous (fun k : Momentum => k 0) by fun_prop)
    continuous_const).measurableSet

theorem measure_le_of_bands {ν : Measure Momentum}
    (h : ∀ n : ℕ, μ.restrict (energyBelow n) ≤ ν) : μ ≤ ν := by
  have a : Monotone (fun n : ℕ => energyBelow n) :=
    fun m n h k hk => (show k 0 ≤ (m:ℝ) from hk).trans (Nat.cast_le.mpr h)
  have b : (⋃ n : ℕ, energyBelow n) = univ :=
    eq_univ_of_forall fun k => mem_iUnion.mpr ⟨⌈k 0⌉₊,Nat.le_ceil (k 0)⟩
  apply Measure.le_iff.mpr
  intro t ht
  have g := Measure.restrict_iUnion_apply_eq_iSup (μ := μ) a.directed_le ht
  rw [b,Measure.restrict_univ] at g
  rw [g]
  exact iSup_le fun n => h n t

omit [CompleteSpace H] in
theorem JointSpectrum.cut_measure_le (S : JointSpectrum H) (e : ℝ) (x : H) :
    S.vectorMeasure (S.cut e x) ≤ S.vectorMeasure x := by
  apply Measure.le_iff.mpr
  intro t ht
  rw [S.setMeasure ht,S.setMeasure ht,← ContinuousLinearMap.mul_apply,
    (S.cut_comm (setSymbol_bounded ht) e).eq,ContinuousLinearMap.mul_apply]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    ((S.cut_band e).apply _) _)

variable (C : MultipletChart Z F) (D : SpectralCoordinates J μ Y C.vacuumScope)

theorem MultipletChart.time_measure {e : ℝ} (he : 0 ≤ e) (v : V) :
    J.vectorMeasure (C.vacuumVector e v) = (C.density D v).restrict (energyBelow e) := by
  rw [D.norm _ (C.mem_scope he v),density,spectralDensity,spectralDensity,
    restrict_withDensity (energyBelow_measurable e),← withDensity_indicator
      (energyBelow_measurable e)]
  apply withDensity_congr_ae
  filter_upwards [D.energy e _ (C.mem_scope he v),C.band_amplitude D he v] with k h a
  rw [C.restrict_vacuum he le_rfl] at h
  by_cases hk : k 0 ≤ e
  · simp [Set.indicator,energyBelow,hk,a hk]
  · rw [if_neg hk] at h
    simp [Set.indicator,energyBelow,hk,h]

theorem MultipletChart.density_le {ν : Measure Momentum} (v : V)
    (h : ∀ e : ℝ, 0 ≤ e → J.vectorMeasure (C.vacuumVector e v) ≤ ν) :
    C.density D v ≤ ν := by
  apply measure_le_of_bands
  intro n
  rw [← C.time_measure D (Nat.cast_nonneg n)]
  exact h n (Nat.cast_nonneg n)

#print axioms XuGap.energyBelow_measurable
#print axioms XuGap.measure_le_of_bands
#print axioms XuGap.JointSpectrum.cut_measure_le
#print axioms XuGap.MultipletChart.time_measure
#print axioms XuGap.MultipletChart.density_le

end XuGap
