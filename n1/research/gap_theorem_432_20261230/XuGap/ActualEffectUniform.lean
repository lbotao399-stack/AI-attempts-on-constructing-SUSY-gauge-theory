import XuGap.ActualEffectShellTail
import XuGap.ActualMeasurementBound
import XuGap.ActualMovingAverage
import XuGap.ActualShellTimeAverage
import XuGap.UndoAverage

noncomputable section

open MeasureTheory Filter Topology

open scoped SchwartzMap InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : JointSpectrum H)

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

end XuGap
