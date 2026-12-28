import XuGap.ActualTestShift
import XuGap.CoreShift
import XuGap.ContinuumSector
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap

theorem actualTestShift_compact (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum→ℂ))
    (x : Momentum) : HasCompactSupport (⇑(actualTestShift x f) : Momentum→ℂ) := by
  unfold HasCompactSupport
  apply (hf.image (continuous_const.add continuous_id)).of_isClosed_subset isClosed_closure
  apply closure_minimal
  rw [actualTestShift_support]
  exact Set.image_mono subset_closure
  exact (hf.image (continuous_const.add continuous_id)).isClosed

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)

theorem actualContinuumSmear_shift (i : ι) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum→ℂ)) (x : Momentum) :
    (X.fields.smear i (actualTestShift x f)).act = S.shiftCore x (X.fields.smear i f).act := by
  apply LinearMap.ext
  intro v
  let A := (X.fields.smear i (actualTestShift x f)).act v
  let B := S.shiftCore x (X.fields.smear i f).act v
  change A=B
  have h (u : S.resolution.smooth) : ⟪(u:H),(A:H)⟫_ℂ=⟪(u:H),(B:H)⟫_ℂ := by
    unfold A B
    rw [X.fields.sample i _ (actualTestShift_compact f hf x)]
    change (∫ y, actualTestShift x f y * (X.fields.form i).read y u v) =
      ⟪(u:H),S.move x ((X.fields.smear i f).act (S.translate (-x) v):H)⟫_ℂ
    have he := S.move_inner (-x) (u:H) ((X.fields.smear i f).act (S.translate (-x) v):H)
    rw [neg_neg] at he
    rw [← he]
    change _ = ⟪(S.translate (-x) u:H),((X.fields.smear i f).act (S.translate (-x) v):H)⟫_ℂ
    rw [X.fields.sample i f hf]
    rw [← integral_add_right_eq_self (fun y : Momentum => actualTestShift x f y * (X.fields.form i).read y u v) x]
    apply integral_congr_ae
    filter_upwards with y
    rw [actualTestShift_apply,add_sub_cancel_right]
    congr 1
    have h := X.translate i (y+x) (-x) u v
    simpa only [add_neg_cancel_right] using h.symm
  have hz := h (A-B)
  have hz' : ⟪((A-B:S.resolution.smooth):H),((A-B:S.resolution.smooth):H)⟫_ℂ=0 := by
    rw [Submodule.coe_sub,inner_sub_right,← Submodule.coe_sub,h,sub_self]
  have he := inner_self_eq_zero.mp hz'
  exact sub_eq_zero.mp (Subtype.ext he)

#print axioms XuGap.actualTestShift_compact
#print axioms XuGap.actualContinuumSmear_shift
end XuGap
