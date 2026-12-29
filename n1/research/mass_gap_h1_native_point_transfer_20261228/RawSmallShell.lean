import D4Bridge.FixedWindowRate

/-! The constant works for all window pairs. The index at which the estimate begins may depend on both windows and on the time derivative. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
open scoped SchwartzMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}


variable (i : ι) (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he₀ : Tendsto e atTop (𝓝 0))
    {s : ℝ}
    (h : Tendsto (fun E : ℝ => ‖physicalPoint (Z.fields.form i) E 0‖ / E^s) (𝓝[>] 0) (𝓝 0))

include he he₀ h in
theorem raw_small_shell (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (r : ℕ) :
    ActualRawLinearShell J U e (actualOriginalTimeReadFamily Z e i f
      (fun n => ↑((e n)^(-s))) r) := by
  refine ⟨1,zero_le_one,?_⟩
  intro j k
  let c := 2+(j:ℝ)+k
  let g := actualTimeDiffIter f r
  let K := 9^3 * weightIntegral (volume : Measure Momentum) * blockTest volume (axis 0) 3 g
  have t := (fixed_window_rate i e he he₀ h c (by unfold c; positivity)).const_mul K
  rw [mul_zero] at t
  have p : (0:ℝ) < 1 * (1 + (j:ℝ) + k) := by positivity
  apply Eventually.filter_mono hU
  filter_upwards [t.eventually (gt_mem_nhds p)] with n hn
  intro v
  let E := e n*c
  let a : ℂ := ↑((e n)^(-s))
  let D := a • physicalPoint (Z.fields.form i) E 0
  have hj : e n*(j+2) ≤ E :=
    mul_le_mul_of_nonneg_left (by dsimp [c]; linarith [Nat.cast_nonneg (α:=ℝ) k]) (he n).le
  have hk : e n*(k+2) ≤ E :=
    mul_le_mul_of_nonneg_left (by dsimp [c]; linarith [Nat.cast_nonneg (α:=ℝ) j]) (he n).le
  change ‖actualEnergyWindow J (e n) j ((a • (Z.fields.smear i (actualScaleProfile (e n) g)).act)
    (actualRawWindowCore J (e n) k v))‖ ≤ _
  have hE : 0 ≤ E := mul_nonneg (he n).le (by unfold c; positivity)
  rw [← actualPointWindow_sample Z i (e n) E (he n) hE j k hj hk a g
    (actualTimeDiffIter_compact f hf r) v]
  apply ContinuousLinearMap.le_of_opNorm_le
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (actualWindowWave_schwartz J (e n) (he n) j k D g 3).trans hn.le

#print axioms XuGap.NativeSchwartz.raw_small_shell
end XuGap.NativeSchwartz
