import OddShell.FixedPadded
import XuGap.ActualPointWindowEq13

/-! The normalized physical smear tends to zero in every fixed window pair. The bound holds before passing to an ultrafilter. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

open ActualUltraPreHilbert
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι)

theorem padded_read_small {a : ℝ} (i : ι)
    (h : Tendsto (fun E : ℝ => ‖physicalPoint (X.fields.form i) E 0‖ / E^a)
      (𝓝[>] 0) (𝓝 0))
    (e : ℕ → ℝ) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
    (j k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ v : H,
      ‖actualEnergyWindow S (e n) j
        (actualScaledReadF X e i f (fun n => ↑((e n)^(-a))) n
          (actualRawWindowCore S (e n) k v))‖ ≤ δ * ‖v‖ := by
  let K := weightIntegral (volume : Measure Momentum) * blockTest volume (axis 0) 0 f
  have t := (fixed_padded_decay X i h e hp he j k).const_mul K
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds hd)] with n hn
  intro v
  let E := e n * (2+(j:ℝ)+k)
  let D := (↑((e n)^(-a)) : ℂ) • physicalPoint (X.fields.form i) E 0
  have hj : e n * (j+2) ≤ E := mul_le_mul_of_nonneg_left
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hp n).le
  have hk : e n * (k+2) ≤ E := mul_le_mul_of_nonneg_left
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hp n).le
  have hE : 0 ≤ E := mul_nonneg (hp n).le (by positivity)
  change ‖actualEnergyWindow S (e n) j (((↑((e n)^(-a)) : ℂ) •
    (X.fields.smear i (actualScaleProfile (e n) f)).act) (actualRawWindowCore S (e n) k v))‖ ≤ _
  rw [← actualPointWindow_sample X i (e n) E (hp n) hE j k hj hk _ f hf v]
  have hb := actualWindowWave_schwartz S (e n) (hp n) j k D f 0
  simp only [pow_zero,one_mul] at hb
  exact ContinuousLinearMap.le_of_opNorm_le _ (hb.trans (le_of_lt hn)) v

#print axioms XuGap.NativeSchwartz.padded_read_small
end XuGap.NativeSchwartz
