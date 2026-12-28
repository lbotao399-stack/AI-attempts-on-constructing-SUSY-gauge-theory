import XuGap.ActualShapeInner
import XuGap.ActualContinuumEvenProductFar
import XuGap.ActualCompactAdjointRow
import XuGap.ApartRegions
noncomputable section
open Set Metric Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i:ι) (g:SpaceTest) (hg:HasCompactSupport (⇑g:Momentum→ℂ)) (y:Spatial)
include hg in
theorem actualShapeShift_original (t:ℝ):
    S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y)=
      (X.fields.smear i (actualTestShift (t • axis 0+spaceVector y) g)).act:=by
  unfold actualCompactShapeEnd
  rw [←actualContinuumSmear_shift X i _ (actualTestShift_compact g hg _),←actualTestShift_add]
theorem actualConjugated_shift (x:Momentum):
    actualCompConjugated (actualTestShift x g)=actualTestShift x (actualCompConjugated g):=by
  ext z
  rw [actualCompConjugated_apply,actualTestShift_apply,actualTestShift_apply,actualCompConjugated_apply]
theorem actualConjugated_compact (hg:HasCompactSupport (⇑g:Momentum→ℂ)):
    HasCompactSupport (⇑(actualCompConjugated g):Momentum→ℂ):=by
  unfold HasCompactSupport
  rwa [actualConjugated_support]
include hg in
theorem actualShapeShift_adjoint (t:ℝ) (u v:S.resolution.smooth):
    ⟪(u:H),(S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y) v:H)⟫_ℂ=
      ⟪(S.shiftCore (t • axis 0) (actualCompactShapeEnd X (X.fields.conjugate i) (actualCompConjugated g) y) u:H),(v:H)⟫_ℂ:=by
  rw [actualShapeShift_original X i g hg,actualShapeShift_original X _ _ (actualConjugated_compact g hg)]
  let h:=actualTestShift (t • axis 0+spaceVector y) g
  have hC:HasCompactSupport (⇑h:Momentum→ℂ):=actualTestShift_compact g hg _
  rw [←actualConjugated_shift g (t • axis 0+spaceVector y),←actualCompactSmear_back X.fields i h hC]
  calc
    _=star ⟪((X.fields.smear i h).act v:H),(u:H)⟫_ℂ:=(inner_conj_symm _ _).symm
    _=star ⟪(v:H),((X.fields.smear i h).back u:H)⟫_ℂ:=congrArg star ((X.fields.smear i h).formal v u)
    _=_:=inner_conj_symm _ _
theorem actualShapeShift_support {r b:ℝ} (hR:tsupport g⊆closedBall 0 r) {t:ℝ} (ht:|t|≤b):
    tsupport (actualTestShift (t • axis 0+spaceVector y) g)⊆closedBall (spaceVector y) (r+b):=by
  intro z hz
  have hz':=actualContinuumSmear_shift_tsupport g (t • axis 0+spaceVector y) hR hz
  rw [mem_closedBall,dist_eq_norm] at hz' ⊢
  have he:z-spaceVector y=(z-(t • axis 0+spaceVector y))+t • axis 0:=by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hz' (by rw [norm_smul,time_axis_norm,mul_one,Real.norm_eq_abs];exact ht))
variable (j:ι) (h:SpaceTest) (hh:HasCompactSupport (⇑h:Momentum→ℂ)) (z:Spatial)
 {r b:ℝ} (hR:tsupport g⊆closedBall 0 r) (hR':tsupport h⊆closedBall 0 r)
 (hsep:6*(r+b)<‖y-z‖)
include hg hh hR hR' hsep in
theorem actualShapeShift_pair (t s:ℝ) (ht:|t|≤b) (hs:|s|≤b):
    S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y)*
      S.shiftCore (s • axis 0) (actualCompactShapeEnd X j h z)=
      gradePhase (X.fields.parity i) (X.fields.parity j) •
      (S.shiftCore (s • axis 0) (actualCompactShapeEnd X j h z)*
       S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y)):=by
  rw [actualShapeShift_original X i g hg,actualShapeShift_original X j h hh]
  have hap:apart (closedBall (spaceVector y) (r+b)) (closedBall (spaceVector z) (r+b)):=
    equal_time_balls (by rfl) (by rw [←map_sub,spaceVector_norm];linarith)
  have hloc:=X.fields.localPair i j _ _ (actualTestShift_compact g hg _) (actualTestShift_compact h hh _)
    (apart_mono hap (actualShapeShift_support g y hR ht) (actualShapeShift_support h z hR' hs))
  rw [hloc]
  by_cases hb:X.fields.parity i && X.fields.parity j <;> simp [gradePhase,hb,neg_one_smul ℂ]
  exact (neg_one_smul ℂ _).symm
#print axioms XuGap.actualShapeShift_original
#print axioms XuGap.actualConjugated_shift
#print axioms XuGap.actualConjugated_compact
#print axioms XuGap.actualShapeShift_adjoint
#print axioms XuGap.actualShapeShift_support
#print axioms XuGap.actualShapeShift_pair
end XuGap
