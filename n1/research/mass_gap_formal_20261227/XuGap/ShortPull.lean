import XuGap.LorentzCoreMap
import XuGap.PlacedLocal

/-!
# A short interval for exchange in each fixed Lorentz frame

The time line pulls back to a possibly tilted line in the lab.
The available interval may shrink as the rapidity increases.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable {x y : Spatial} {r : ℝ}

def LorentzAction.tilt (A : LorentzAction S L) (g : L) (e : GapScale) (t : ℝ) :=
  (A.position g).symm (scaledPosition e t 0)

theorem LorentzAction.tilt_cont (A : LorentzAction S L) (g : L) (e : GapScale) :
    Continuous (A.tilt g e) :=
  ((A.position g).symm.toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_const.smul (jointVector.continuous.comp (continuous_id.prodMk continuous_const)))

theorem LorentzAction.short (A : LorentzAction S L) (g : L) (e : GapScale) (hr : 0 < r) :
    ∃ φ : ContDiffBump (0:ℝ), ∀ t : ℝ, |t| < φ.rOut →
      ‖A.tilt g e t‖ ≤ (e:ℝ)⁻¹*r := by
  have h0 : A.tilt g e 0 = 0 := by
    change (A.position g).symm ((e:ℝ)⁻¹ • jointVector 0) = 0
    simp
  have h := (A.tilt_cont g e).continuousAt (x := 0)
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp h _
    (mul_pos (inv_pos.mpr e.property.1) hr)
  refine ⟨⟨δ/2,δ,by positivity,by linarith⟩,fun t ht => ?_⟩
  simpa only [h0,dist_zero_right] using
    (hδ (show dist t 0 < δ by rwa [dist_zero_right,Real.norm_eq_abs])).le

theorem columnBall_drift {z : Momentum} (hz : ‖z‖ ≤ (e:ℝ)⁻¹*r) :
    translated z (columnBall e r x) ⊆ columnBall e (r+r) x := by
  intro w hw
  change w-z ∈ columnBall e r x at hw
  rw [columnBall,Metric.mem_closedBall,dist_eq_norm] at hw ⊢
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub w (w-z) _).trans ?_
  rw [sub_sub_cancel]
  exact add_le_add hz hw

#print axioms XuGap.LorentzAction.tilt_cont
#print axioms XuGap.LorentzAction.short
#print axioms XuGap.columnBall_drift

end XuGap
