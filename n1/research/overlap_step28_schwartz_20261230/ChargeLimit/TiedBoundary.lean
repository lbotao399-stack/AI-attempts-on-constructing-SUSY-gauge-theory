import ChargeLimit.TiedHeight
import ChargeLimit.EnvelopeBoundary

/-! Approach the real edge in two steps. First let the gap at j
close, then send all the remaining gaps to zero. These are iterated
limits, with no claim of a joint boundary estimate. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform
namespace ChargeLimit.Rotation
open Ordered Tubes Reconstruction
variable {k : ℕ} {D : Data} {t : ℝ}

def partialMoment (D : Data) (l : Fin k → Paper.Field) (f : Fin k → Test)
    (j : Fin k) (t : ℝ) := slide (D.momentum l) (layer j) t (𝓕⁻ (productTest f))

theorem close_gap (h : Envelope D) (l : Fin k → Paper.Field) (f : Fin k → Test)
    (j : Fin k) (ht : 0 ≤ t) :
    Tendsto (fun ε => ∫ x : Points k, packet f x * D.extension l (tied j t ε x))
      (𝓝[>] 0) (𝓝 (partialMoment D l f j t)) := by
  have hr := envelope_iff.mp h l
  apply ((hr.cuts.slide (layer j) ht).edge (productTest f)).2.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he (x : Points k) : D.extension l (tied j t ε x) =
      continuation (slide (D.momentum l) (layer j) t) (shifted ε x) := by
    rw [hr.provides.eq (tied_tube j ht hε x),
      (layer_weak j).continuation hr.cuts ht (shifted_inside hε x) (tied_tube j ht hε x)]
    rfl
  simp_rw [he]
  exact volume_formula (fun x =>
    packet f x * continuation (slide (D.momentum l) (layer j) t) (shifted ε x))

theorem close_rest (h : Envelope D) (l : Fin k → Paper.Field) (f : Fin k → Test) (j : Fin k) :
    Tendsto (partialMoment D l f j) (𝓝[>] 0) (𝓝 (D.moment (tuple l f))) := by
  have hr := envelope_iff.mp h l
  rw [hr.moment]
  exact (layer_weak j).edge hr.cuts _

end ChargeLimit.Rotation
