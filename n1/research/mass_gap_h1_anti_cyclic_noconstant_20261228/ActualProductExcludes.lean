import XuGap.ActualLocalWordFar
import XuGap.RecoverCentered
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (D:Module.End ℂ S.resolution.smooth)
 (hLocal:∀ A∈X.fields.fields univ,∀ x:Momentum,∀ᶠ n:ℕ in atTop,
    Commute (S.shiftCore (spaceRay n+x) D) A.act)
 (F:PointForm S.resolution.pieces)
 (hF:∀ x u v,F.read x u v=⟪(u:H),(S.shiftCore x D v:H)⟫_ℂ)
include hLocal hF in
theorem actualGenerated_farScalar (u v:S.resolution.smooth) (hv:v∈X.fields.generated):
    ∃ w:H,∀ x:Momentum,∀ᶠ n:ℕ in atTop,
      F.read (spaceRay n+x) u v=⟪w,S.move (spaceRay n+x) (D X.fields.vacuum:H)⟫_ℂ:=by
  unfold ContinuumFields.generated at hv
  induction hv using Submodule.span_induction with
  | mem v hv=>
    obtain ⟨l,rfl⟩:=hv
    exact ⟨((actualLocalWordCore X l).back u:H),actualLocalWordCore_farScalar X D hLocal F hF u l⟩
  | zero=>exact ⟨0,fun _=>Eventually.of_forall fun _=>by simp⟩
  | add a b _ _ ha hb=>
    obtain ⟨wa,ha⟩:=ha
    obtain ⟨wb,hb⟩:=hb
    refine ⟨wa+wb,fun x=>?_⟩
    filter_upwards [ha x,hb x] with n hn hn'
    rw [map_add,hn,hn',inner_add_left]
  | smul c a _ ha=>
    obtain ⟨wa,ha⟩:=ha
    refine ⟨star c • wa,fun x=>?_⟩
    filter_upwards [ha x] with n hn
    rw [map_smul,hn,inner_smul_left,smul_eq_mul]
    change c*_=star (star c)*_
    rw [star_star]

include hLocal hF in
theorem actualOriginalProduct_excludes (h0:⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ=0)
    (g:𝓢(Momentum,ℂ)) (τ:ℝ) (u v:S.resolution.smooth):
    ExcludesConstant (spaceSmear g (fun x=>F.read x u v) τ):=by
  obtain ⟨a,ha⟩:=X.cyclic v (F.m+2)
  obtain ⟨δ,hδ,hf⟩:=F.approximate (u:=u) (v:=v) (a:=fun _=>u) (b:=fun n=>(a n).val) (by simp) ha
  refine ExcludesConstant.limit (B:=fun n=>spaceSmear g (fun x=>F.read x u (a n).val) τ)
    (δ:=fun n=>(∫ y,‖g y‖)*δ n) ?_ (by simpa using hδ.const_mul (∫ y,‖g y‖)) ?_
  · intro n
    obtain ⟨w,hw⟩:=actualGenerated_farScalar X D hLocal F hF u (a n).val (a n).property
    exact actualFarSmear_excludes X.translations (F.regular u (a n).val) (D X.fields.vacuum:H) w
      h0 hw S.move_strong g τ
  · intro n x
    unfold spaceSmear
    rw [←integral_sub (spaceSmear_int (F.regular u (a n).val) τ g x)
      (spaceSmear_int (F.regular u v) τ g x)]
    simp_rw [←mul_sub]
    exact convolution_L1 volume _ g.integrable (U:=fun y=>F.read (x+shellShift τ y) u (a n).val-
      F.read (x+shellShift τ y) u v) fun _=>hf n _

#print axioms XuGap.actualGenerated_farScalar
#print axioms XuGap.actualOriginalProduct_excludes
end XuGap
