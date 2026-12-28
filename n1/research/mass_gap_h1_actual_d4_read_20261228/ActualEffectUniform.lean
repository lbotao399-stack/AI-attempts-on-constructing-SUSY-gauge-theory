import XuGap.ActualEffectShellTail
import XuGap.ActualMovingAverage
import XuGap.ActualShellTimeAverage
import XuGap.ActualMeasurementBound
import XuGap.UndoAverage
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualSmoothedEffect_shellTail (Q : FieldGraph H) (t E r : ℝ) (he : 0 < E) (hr : 0 < r)
    (f : TimeTest) (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x) (hc : Continuous h) (hi : Integrable h) (h0 : 0 < h 0)
    (g : 𝓢(Momentum,ℂ))
    (hAvg : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      ∀ v : H, T.cut E v=v →
      (∫ x, actualBroadWeight h n x*
        (actualSpatialMatrix T (Q.effect t) v (splitPosition (r • shellShift τ x))).re) ≤ C*Real.sqrt τ*‖v‖^2) :
    Tendsto (fun j => shellRead g (shrinkingTransfer (r*E) j) (T.moving (T.average r (Q.effect t) f) E r))
        atTop (𝓝 0) := by
  have hTail := actualEffect_shellTail T Q t E r he hr h hp hc hi h0 g hAvg
  obtain ⟨hTransfer⟩ := T.transfers (Q.effect t) he.le hr.le
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simp only [sub_zero]
  have hlim := hTail.norm.const_mul (∫ t,‖f t‖)
  simp only [norm_zero,mul_zero] at hlim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
  change ‖shellRead g (shrinkingTransfer (r*E) j) (T.moving (T.average r (Q.effect t) f) E r)‖ ≤ _
  rw [show T.moving (T.average r (Q.effect t) f) E r = fun x => ∫ t₀, f t₀ • T.moving (Q.effect t) E r (t₀ • axis 0+x) from
    funext (actualMoving_average T E r he.le (Q.effect t) f)]
  exact actualShell_timeAverage_bound (T.moving_regular (Q.effect t) he.le r) hTransfer f g
    (shrinkingTransfer (r*E) j) (axis 0)

variable (G : Superalgebra T.resolution.smooth) (grade : Grading T.resolution.smooth)
variable (w : WardCore G grade) (p : EnergyCut (G.P 0) T.cut) {K : ℝ} (hk : 0 ≤ K)
include w hk in
theorem actualEffect_uniform_measurement (f : ShortSeed (1/16)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E r : ℝ} (he : 0 < E) (hr : 0 < r), r*E ≤ 1 →
      ∀ (Q : FieldGraph H) (t : ℝ) (A : LocalReading G grade r K),
      A.op=T.average r (Q.effect t) f.f →
      MeasurementOrbit grade p he hr 24 K (T.moving A.op E r) →
      Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer (r*E) j)
        (T.moving (Q.effect t) E r)) atTop (𝓝 0) →
      ‖compressed (T.cut E) (Q.effect t)‖≤C*(r*E) := by
  obtain ⟨C,hC,h⟩ := actualMeasurement_bound T G grade w p hk
  refine ⟨C+1,by positivity,?_⟩
  intro E r he hr hsmall Q t A hA o hTail
  obtain ⟨hTransfer⟩ := T.transfers (Q.effect t) he.le hr.le
  have ht : Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer (r*E) j) (T.moving A.op E r)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero]
    have hlim := hTail.norm
    simp only [norm_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
    change ‖shellRead centerTest.test (shrinkingTransfer (r*E) j) (T.moving A.op E r)‖ ≤ _
    rw [hA,show T.moving (T.average r (Q.effect t) f.f) E r =
      fun x => ∫ t₀, f.f t₀ • T.moving (Q.effect t) E r (t₀ • axis 0+x) from
        funext (actualMoving_average T E r he.le (Q.effect t) f.f)]
    simpa only [f.norm,one_mul] using actualShell_timeAverage_bound
      (T.moving_regular (Q.effect t) he.le r) hTransfer f.f centerTest.test
      (shrinkingTransfer (r*E) j) (axis 0)
  have hb := h he hr hsmall A o ht
  have he' := T.undo_average he.le hr.le (Q.effect_contract t) f
  rw [← hA] at he'
  rw [add_mul,one_mul]
  calc
    ‖compressed (T.cut E) (Q.effect t)‖ ≤
      ‖compressed (T.cut E) A.op-compressed (T.cut E) (Q.effect t)‖ + ‖compressed (T.cut E) A.op‖ := by
        rw [norm_sub_rev]
        calc
          _ = ‖compressed (T.cut E) (Q.effect t)-compressed (T.cut E) A.op+compressed (T.cut E) A.op‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
    _ ≤ C*(r*E)+r*E := by linarith
#print axioms XuGap.actualSmoothedEffect_shellTail
#print axioms XuGap.actualEffect_uniform_measurement
end XuGap
