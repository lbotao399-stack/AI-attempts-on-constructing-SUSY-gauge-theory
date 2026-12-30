import StressNoise.Comparison

/-! One finite reciprocal window for all lower cutoffs, with no supplied upper bound. The three numbers may be corrupted before interpolation. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)
variable {t : ℝ}

def accepts (u : ℕ → Triple) : Prop :=
  ∃ k : ℕ, lowMean (fun n => score k (u n))

include P cover hz in
theorem recover_noisy (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {u : ℕ → Triple}
    (hu : reliable u (tape C z t e)) :
    accepts u ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · rintro ⟨k,hk⟩
    have hc := lowMean_transfer (score_tracks hu (Nat.cast_nonneg k)) hk
    apply (trace_mean P cover hz ht e).mp
    exact mean_mono (gain_pos (Nat.cast_nonneg k)) (fun n => (trace_bounds P ht e n).1)
      (dominates P ht e (Nat.cast_nonneg k)) hc
  · rintro ⟨κ,_,h⟩
    obtain ⟨k,hk⟩ := exists_nat_gt |κ⁻¹|
    refine ⟨k,(lowMean_iff (score_tracks hu (Nat.cast_nonneg k))).mpr ?_⟩
    have hzero (n : ℕ) : target k (tape C z t e n) = 0 :=
      hit_zero hk.le (common_zero P ht e h n)
    intro ε hε N
    refine ⟨N+1,Nat.le_succ _,?_⟩
    simp only [hzero,Finset.sum_const_zero,abs_zero]
    positivity

include P cover hz in
theorem full_means (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {u : ℕ → Triple}
    (hu : reliable u (tape C z t e)) :
    (∃ k : ℕ, tracks (fun n => score k (u n)) (fun _ => 0)) ↔
      ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · rintro ⟨k,hk⟩
    refine (recover_noisy P cover hz ht e hu).mp ⟨k,(lowMean_iff hk).mpr ?_⟩
    intro ε hε N
    refine ⟨N+1,Nat.le_succ _,?_⟩
    rw [Finset.sum_const_zero,abs_zero]
    positivity
  · rintro ⟨κ,_,h⟩
    obtain ⟨k,hk⟩ := exists_nat_gt |κ⁻¹|
    have hz' : (fun n => target k (tape C z t e n)) = fun _ => 0 :=
      funext fun n => hit_zero hk.le (common_zero P ht e h n)
    exact ⟨k,hz' ▸ score_tracks hu (Nat.cast_nonneg k)⟩

#print axioms XuGap.StressNoise.accepts
#print axioms XuGap.StressNoise.recover_noisy
#print axioms XuGap.StressNoise.full_means

end XuGap.StressNoise
