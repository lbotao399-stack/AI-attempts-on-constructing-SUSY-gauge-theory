import StressNoise.Spikes
import StressNoise.Gap

/-! Exact choice of reporting protocol. Their reliability guarantees are independent even in the elementary model. -/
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

theorem independent :
    (∃ u, reliable u (fun _ => flat) ∧ ¬ signed u (fun _ => flat)) ∧
    (∃ u, signed u (fun _ => flat) ∧ ¬ reliable u (fun _ => flat)) :=
  ⟨⟨_,spikes_reliable,spikes_unsigned⟩,⟨_,alternate_signed,alternate_unreliable⟩⟩

def decision (u : ℕ → Triple) (q : ℕ → Curve) : Prop :=
  (reliable u q ∧ accepts u) ∨ (signed u q ∧ pooled (grow u))

include P cover hz in
theorem characterize (ht : 0 ≤ t) (e : Menu K ↪ ℕ) (u : ℕ → Triple) :
    decision u (tape C z t e) ↔
      (reliable u (tape C z t e) ∨ signed u (tape C z t e)) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · rintro (⟨h,a⟩|⟨h,a⟩)
    · exact ⟨Or.inl h,(recover_noisy P cover hz ht e h).mp a⟩
    · exact ⟨Or.inr h,(recover_signed P cover hz ht e h).mp a⟩
  · rintro ⟨h|h,hκ⟩
    · exact Or.inl ⟨h,(recover_noisy P cover hz ht e h).mpr hκ⟩
    · exact Or.inr ⟨h,(recover_signed P cover hz ht e h).mpr hκ⟩

#print axioms XuGap.StressNoise.independent
#print axioms XuGap.StressNoise.decision
#print axioms XuGap.StressNoise.characterize

end XuGap.StressNoise
