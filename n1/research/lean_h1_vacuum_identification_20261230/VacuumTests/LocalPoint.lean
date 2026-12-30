import VacuumTests.Silence
import H1Sampling.Densities

/-! Local multiplication on smooth test vectors. Translate the detector and the state together to move a point into the laboratory. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz

theorem small_support {O : Set Momentum} (ho : IsOpen O) {z : Momentum} (hz : z ∈ O) :
    ∀ᶠ n in atTop, tsupport (localSample z n) ⊆ O := by
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho z hz
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  have he : tsupport (localSample z n) ⊆ closedBall z (localBump z n).rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply ball_subset_closedBall
    rw [← (localBump z n).support_normed_eq (μ := volume)]
    exact fun e => hx (show ((localBump z n).normed volume x : ℂ) = 0 by rw [e,Complex.ofReal_zero])
  exact he.trans ((closedBall_subset_ball (show (localBump z n).rOut < δ from hn)).trans hd)

def tested (Z : ContinuumSector J Λ ι) (O : Set Momentum) (v : J.resolution.smooth) : Prop :=
  ∀ u : J.resolution.smooth, silent Z.fields O u → ⟪u,v⟫_ℂ = 0

variable {O : Set Momentum} {u v : J.resolution.smooth}

theorem translate_tested (ho : IsOpen O) (hv : tested Z O v) (x : Momentum) :
    tested Z O (J.translate x v) := by
  intro w hw
  have h := hv (J.translate (-x) w) (silent_translations ho hw (-x))
  change ⟪J.move (-x) w,v⟫_ℂ = 0 at h
  rwa [J.move_inner,neg_neg] at h

theorem read_inside (ho : IsOpen O) {z : Momentum} (hz : z ∈ O)
    (hu : silent Z.fields O u) (hv : tested Z O v) (i : ι) :
    (Z.fields.form i).read z u v = 0 := by
  apply tendsto_nhds_unique (localSample_limit z ((Z.fields.form i).continuous u v))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [small_support ho hz] with n hn
  have h := hv _ (silent_back hu i _ (localSample_compact z n) hn)
  rw [← Z.fields.sample i _ (localSample_compact z n) u v]
  exact h.symm.trans ((Z.fields.smear i (localSample z n)).reverse.formal u v)

theorem read_anywhere (ho : IsOpen O) (hne : O.Nonempty)
    (hu : silent Z.fields O u) (hv : tested Z O v) (i : ι) (x : Momentum) :
    (Z.fields.form i).read x u v = 0 := by
  obtain ⟨z,hz⟩ := hne
  rw [← Z.translate i x (z-x),add_sub_cancel]
  exact read_inside ho hz (silent_translations ho hu _) (translate_tested ho hv _) i

#print axioms XuGap.VacuumTests.small_support
#print axioms XuGap.VacuumTests.tested
#print axioms XuGap.VacuumTests.translate_tested
#print axioms XuGap.VacuumTests.read_inside
#print axioms XuGap.VacuumTests.read_anywhere

end XuGap.VacuumTests
