import ExactContacts.AverageReading

/-!
# Convergence for arbitrary nonzero laws on shrinking patches
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped Matrix.L2OpNorm

omit [NeZero n] in
theorem patch_order (A : Config n) {u v : ℝ} (l : u ≤ v) : patch A u ⊆ patch A v := by
  intro U h
  exact (patch_mem _ _ _).mpr fun i => ((patch_mem _ _ _).mp h i).trans_le l

theorem patch_volume (A : Config n) {M : ℕ} (m : 0 < M) :
    (linkMeasure n).restrict (patch A ((M:ℝ)⁻¹ / n)) ≠ 0 := by
  rw [Ne,Measure.restrict_eq_zero]
  exact (ENNReal.toReal_pos_iff.mp ((fine_volume_pos m).trans_le (ball_volume m A))).1.ne'

variable (p : PatchChoice) (b : ℕ → Geometry) (e : Tendsto (fun j => (b j).n) atTop atTop)
    (β : ℕ → ℝ) (a : ∀ j, 0 ≤ β j)
    (μ : ∀ j, Measure (Config (b j).n)) [∀ j, IsFiniteMeasure (μ j)]
    (q : ∀ j, μ j ≠ 0) (ρ : ℕ → ℝ) (r : Tendsto ρ atTop (𝓝 0))
    (v : ∀ᶠ j in atTop, ∀ᵐ U ∂μ j,
      U ∈ patch (XuGap.MagneticGrid.reference p.s.ε (b j).n) (ρ j / (b j).n))
    (h k : C(UnitBox,ℝ)) {x y : CellSpace} (f : FixedLines p.s x y)

include e a q r v f in
theorem shrinking_reading :
    (∀ᶠ j in atTop, 0 < ∫ U, sectorDensity (β j) U ∂μ j) ∧
    Tendsto (fun j => (∫ U, sampledPair h k (β j) U ∂μ j) /
        Complex.ofReal (∫ U, sectorDensity (β j) U ∂μ j))
      atTop (𝓝 (continuumPair h k x y)) := by
  have t (ε : ℝ) (u : 0 < ε) : ∀ᶠ j in atTop,
      0 < ∫ U, sectorDensity (β j) U ∂μ j ∧
      ‖(∫ U, sampledPair h k (β j) U ∂μ j) / Complex.ofReal (∫ U, sectorDensity (β j) U ∂μ j) -
        continuumPair h k x y‖ < ε := by
    obtain ⟨M,m,g⟩ := even_accuracy p.s h k u
    have w : 0 < (M:ℝ)⁻¹ := by positivity
    filter_upwards [e.eventually g,r.eventually_lt_const w,v] with j z l d
    exact average_reading p (b j) (z (b j).even) f w (a j) (q j)
      (d.mono fun _ g' => patch_order _ (div_le_div_of_nonneg_right l.le (by positivity)) g')
  refine ⟨(t 1 zero_lt_one).mono fun _ j => j.1,Metric.tendsto_nhds.mpr fun ε u => ?_⟩
  filter_upwards [t ε u] with j w
  rw [dist_eq_norm]
  exact w.2

end ExactContacts.Marked
