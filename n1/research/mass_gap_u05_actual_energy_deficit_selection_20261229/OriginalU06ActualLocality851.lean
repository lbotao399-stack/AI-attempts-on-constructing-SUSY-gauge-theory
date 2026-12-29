import XuGap.OriginalU06ActualTransport851
import XuGap.OriginalU11RawWordWard851

/-! Actual compact local fields from one original heat-read family.
 Spacelike locality is paid by original ordered word spectator
 matrix equality, then extends on the same graph without U11. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] [AddCommGroup V] [Module ℂ V] {S:JointSpectrum H}
 (L:V→ₗ[ℂ] S.resolution.smooth)
 (hL:OriginalWordGraphDense851 S (LinearMap.range L))
 (M B:OriginalU06HeatFamily851 S) (f g:SpaceTest) (p q:Bool)

include hL in
theorem originalU06ActualLocality851
  (h:∀ u v:V,
    ⟪(originalU06ActualSmear851 M f (originalU06ActualSmear851 B g (L u)):H),(L v:H)⟫_ℂ=
    if p&&q then -⟪(originalU06ActualSmear851 B g (originalU06ActualSmear851 M f (L u)):H),(L v:H)⟫_ℂ
    else ⟪(originalU06ActualSmear851 B g (originalU06ActualSmear851 M f (L u)):H),(L v:H)⟫_ℂ):
    originalU06ActualSmear851 M f*originalU06ActualSmear851 B g=
      if p&&q then -(originalU06ActualSmear851 B g*originalU06ActualSmear851 M f)
      else originalU06ActualSmear851 B g*originalU06ActualSmear851 M f:=by
  have hm:=originalU06ActualSmear_regular851 M f
  have hb:=originalU06ActualSmear_regular851 B g
  refine originalGraphDense_matrixEq851 S L hL _ _
    (ActualSeminormRegular.mul S hm hb) ?_ ?_
  · cases p <;> cases q <;> simp only [Bool.and, Bool.false_eq_true,if_false,if_true]
    all_goals first
      | exact ActualSeminormRegular.mul S hb hm
      | simpa only [zero_sub] using originalRegularSub851 S (originalRegularZero851 S)
          (ActualSeminormRegular.mul S hb hm)
  · intro u v
    cases p <;> cases q <;> simpa [LinearMap.neg_apply,Module.End.mul_apply,Submodule.coe_neg,inner_neg_left] using h u v

#print axioms XuGap.NativeSchwartz.originalU06ActualLocality851
end XuGap.NativeSchwartz
