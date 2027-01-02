import Su2Construction.Tail
import Su2Construction.Hopping

/-! Uniform decay in lattice units and local dependence in an arbitrary
admitted background. All distances use the actual signed torus hops. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n] {d : ℕ} {A : Config n → Op n}

theorem LocalRows.comparison (h : LocalRows d A) (U V : Config n) (P Q : Op n)
    (i j : Slot n) (ha : agreeAt d i.1 U V) :
    ‖P i j - Q i j‖ ≤ ‖P - A U‖ + ‖Q - A V‖ := by
  have he : P i j - Q i j = (P - A U) i j - (Q - A V) i j := by
    rw [Matrix.sub_apply,Matrix.sub_apply,h.equal U V i j ha]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (entry_bound _ i j) (entry_bound _ i j))

theorem LocalRows.outside (h : LocalRows d A) (U : Config n) (P : Op n)
    (i j : Slot n) (ha : ¬ reachable d i.1 j.1) :
    ‖P i j‖ ≤ ‖P - A U‖ := by
  simpa only [Matrix.sub_apply,h.range U i j ha,sub_zero] using entry_bound (P - A U) i j

theorem off_diagonal (β m : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) (L : ℕ)
    (i j : Slot n) (ha : ¬ reachable (1+2*L) i.1 j.1) :
    ‖overlap U i j‖ ≤ 256 * (1023/1024:ℝ)^L ∧
    ‖majoranaMatrix U m i j‖ ≤ |1-m| * (256 * (1023/1024:ℝ)^L) :=
  ⟨((polynomial_rows L).outside U _ i j ha).trans (overlap_tail _ _ h L),
    ((kernel_rows L m).outside U _ i j ha).trans (kernel_tail _ _ _ h L)⟩

theorem local_dependence (β m : ℝ) (U V : Config n) (hu : gaugeDensity β U ≠ 0)
    (hv : gaugeDensity β V ≠ 0) (L : ℕ) (i j : Slot n) (ha : agreeAt (1+2*L) i.1 U V) :
    ‖overlap U i j - overlap V i j‖ ≤ 512 * (1023/1024:ℝ)^L ∧
    ‖majoranaMatrix U m i j - majoranaMatrix V m i j‖ ≤
      |1-m| * (512 * (1023/1024:ℝ)^L) := by
  constructor
  · refine ((polynomial_rows L).comparison U V _ _ i j ha).trans
      ((add_le_add (overlap_tail _ _ hu L) (overlap_tail _ _ hv L)).trans ?_)
    exact le_of_eq (by ring)
  · refine ((kernel_rows L m).comparison U V _ _ i j ha).trans
      ((add_le_add (kernel_tail _ _ _ hu L) (kernel_tail _ _ _ hv L)).trans ?_)
    exact le_of_eq (by ring)

theorem uniform_cutoff (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (r : FixedRegulator) (U : r.gaugeConfig),
      gaugeDensity r.beta U ≠ 0 →
      ‖overlap U - partialOverlap L U‖ < ε ∧
      ∀ m ∈ Set.Icc (0:ℝ) 1, ‖majoranaMatrix U m - partialKernel L U m‖ < ε := by
  have hq : Tendsto (fun L : ℕ => 256 * (1023/1024:ℝ)^L) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1023/1024:ℝ)) (by norm_num)).const_mul (256:ℝ)
  obtain ⟨L₀,h⟩ := eventually_atTop.1 (hq.eventually (gt_mem_nhds hε))
  refine ⟨L₀,fun L hL r U hu => ⟨(overlap_tail _ _ hu L).trans_lt (h L hL),?_⟩⟩
  intro m hm
  have hab : |1-m| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hm.2)]
    exact sub_le_self _ hm.1
  exact (kernel_tail _ m _ hu L).trans_lt
    ((mul_le_of_le_one_left (by positivity) hab).trans_lt (h L hL))

end XuGap.Su2Construction
end
