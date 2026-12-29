import XuGap.PhysicalSmear
import XuGap.RealSmear
import XuGap.ActualCommonRNU18Registry
import XuGap.ActualOperators8Catalogue

/-! The translation of a single weak Ward identity at the origin gives the graded action on every compact smear. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000

variable {H Λ ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)
local notation "D" => J.resolution.smooth

theorem origin_ward (Q B : Module.End ℂ (D)) (adj : CoreAdjoint B Q)
    (hq : ∀ x v, Q (J.translate x v) = J.translate x (Q v))
    (hb : ∀ x v, B (J.translate x v) = J.translate x (B v))
    (i k : ι) (b : Bool)
    (origin : ∀ u v, (Z.fields.form k).read 0 u v =
      (Z.fields.form i).read 0 (B u) v -
        actualRNFieldParityScalar b * (Z.fields.form i).read 0 u (Q v))
    (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    gradedDiff Q (Z.fields.smear i f).act b = (Z.fields.smear k f).act := by
  apply core_operator_ext
  intro u v
  have ht (x : Momentum) : (Z.fields.form k).read x u v =
      (Z.fields.form i).read x (B u) v -
      actualRNFieldParityScalar b * (Z.fields.form i).read x u (Q v) := by
    simpa only [hb,hq,Z.read_origin] using origin (J.translate (-x) u) (J.translate (-x) v)
  let F := (Z.fields.smear i f).act
  have ha : ⟪(u:H),(gradedDiff Q F b v:H)⟫_ℂ =
      ⟪(B u:H),(F v:H)⟫_ℂ - actualRNFieldParityScalar b * ⟪(u:H),(F (Q v):H)⟫_ℂ := by
    have e : ⟪(B u:H),(F v:H)⟫_ℂ = ⟪(u:H),(Q (F v):H)⟫_ℂ := adj u (F v)
    cases b <;> simp [gradedDiff,oddDiff,actualRNFieldParityScalar,e,inner_add_right,inner_sub_right]
  rw [ha]
  unfold F
  rw [Z.fields.sample i f hf,Z.fields.sample i f hf,Z.fields.sample k f hf,
    ← integral_const_mul,← integral_sub (Z.sample_integrable i f hf (B u) v)
      ((Z.sample_integrable i f hf u (Q v)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ht,mul_sub,mul_left_comm (f x) (actualRNFieldParityScalar b)]

#print axioms XuGap.NativeSchwartz.origin_ward
end XuGap.NativeSchwartz
