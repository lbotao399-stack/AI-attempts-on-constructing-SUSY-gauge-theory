import D4Bridge.Density
import XuGap.PhysicalBand
import XuGap.SchwartzBlock

/-!
# Testing the original two-sided blocks

The test enters linearly under the integral. All continuity estimates in
this file are for a fixed triple of indices, before uniform boundedness.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (B : SpaceTest → NativeCutBlocks S e)
    (D : ℕ → ℕ → ℕ → H →L[ℂ] H)

/-- A single array, independent of the test. No uniform norm estimate on D
is required. The two cutoffs are independent. -/
def Tested : Prop :=
  ∀ (f : SpaceTest) (l m i : ℕ), (B f).data l m i =
    ∫ x, f x • (wave S (e i*l) (e i)⁻¹ x * D l m i * wave S (e i*m) (-(e i)⁻¹) x)

private theorem bounded_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A : Momentum → F) (hc : Continuous A) (M : ℝ)
    (hm : ∀ x, ‖A x‖ ≤ M) :
    ∃ L : SpaceTest →L[ℂ] F, ∀ f, L f = ∫ x, f x • A x := by
  have integr (f : SpaceTest) := smear_integrable volume f hc hm
  let L : SpaceTest →ₗ[ℂ] F := {
    toFun := fun f => ∫ x, f x • A x
    map_add' := fun f g => by
      simp only [SchwartzMap.add_apply,add_smul]
      exact integral_add (integr f) (integr g)
    map_smul' := fun c f => by
      simp only [SchwartzMap.smul_apply,smul_eq_mul,mul_smul,integral_smul,RingHom.id_apply] }
  have hsm : Continuous (smearTest (volume : Measure Momentum)) :=
    ((schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm (0,0)).add
      ((schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm
        ((volume : Measure Momentum).integrablePower,0))
  refine ⟨⟨L, ?_⟩,fun _ => rfl⟩
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  let ν : Measure Momentum := volume
  have h0 : Tendsto (fun f => weightIntegral ν * smearTest ν f * M)
      (𝓝 (0 : SpaceTest)) (𝓝 0) := by
    simpa only [map_zero,mul_zero,zero_mul] using
      (((hsm.tendsto 0).const_mul (weightIntegral ν)).mul_const M)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) h0
  change ‖∫ x, f x • A x‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  have ib : Integrable (fun x => ‖f x‖ * M) ν := f.integrable.norm.mul_const M
  refine (integral_mono (integr f).norm ib (fun x => ?_)).trans ?_
  · simp only [norm_smul]
    exact mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (schwartz_L1 ν f) ((norm_nonneg _).trans (hm 0))

variable (hread : Tested S e B D)
include he hread in
theorem block_read (l m i : ℕ) :
    ∃ L : SpaceTest →L[ℂ] (H →L[ℂ] H), ∀ f, L f = (B f).data l m i := by
  let A (x : Momentum) :=
    wave S (e i*l) (e i)⁻¹ x * D l m i * wave S (e i*m) (-(e i)⁻¹) x
  have cont (b : ℝ) (hb : 0 ≤ b) (r : ℝ) : Continuous (wave S b r) :=
    (S.bandWave_cont hb).comp (continuous_const.smul continuous_id)
  have nonneg (j : ℕ) : 0 ≤ e i*j := mul_nonneg (he i) (Nat.cast_nonneg _)
  have hc : Continuous A :=
    ((cont _ (nonneg l) _).mul continuous_const).mul (cont _ (nonneg m) _)
  have hm (x : Momentum) : ‖A x‖ ≤ ‖D l m i‖ := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (S.bandWave_norm _ _)).trans
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.bandWave_norm _ _))
  obtain ⟨L,hL⟩ := bounded_test A hc _ hm
  exact ⟨L,fun f => (hL f).trans (hread f l m i).symm⟩

#print axioms XuGap.NativeSchwartz.Tested
#print axioms XuGap.NativeSchwartz.block_read
end XuGap.NativeSchwartz
