import XuGap.ActualLocalWordFar
import XuGap.ActualSeminormRegular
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
def actualCoreMatrix (u v:S.resolution.smooth) (x:Momentum):ℂ:=
  ⟪(u:H),(S.shiftCore x D v:H)⟫_ℂ
include hLocal in
theorem actualCoreMatrix_far (u:S.resolution.smooth) (l:List (X.fields.fields univ)) (x:Momentum):
    ∀ᶠ n:ℕ in atTop,actualCoreMatrix (S:=S) D u (X.fields.word l) (spaceRay n+x)=
      ⟪((actualLocalWordCore X l).back u:H),S.move (spaceRay n+x) (D X.fields.vacuum:H)⟫_ℂ:=by
  filter_upwards [actualLocalWordCore_far X D hLocal l x] with n hn
  unfold actualCoreMatrix
  rw [←actualLocalWordCore_act]
  have he:=congrArg (fun W:Module.End ℂ S.resolution.smooth=>W X.fields.vacuum) hn.eq
  change S.shiftCore (spaceRay n+x) D ((actualLocalWordCore X l).act X.fields.vacuum)=
    (actualLocalWordCore X l).act (S.shiftCore (spaceRay n+x) D X.fields.vacuum) at he
  rw [he]
  have hb:⟪((actualLocalWordCore X l).back u:H),(S.shiftCore (spaceRay n+x) D X.fields.vacuum:H)⟫_ℂ=
    ⟪(u:H),((actualLocalWordCore X l).act (S.shiftCore (spaceRay n+x) D X.fields.vacuum):H)⟫_ℂ:=
    (actualLocalWordCore X l).reverse.formal u _
  rw [←hb,actualCenteredCore_shiftVacuum]
include hLocal in
theorem actualCoreMatrix_farGenerated (u v:S.resolution.smooth) (hv:v∈X.fields.generated):
    ∃ w:H,∀ x:Momentum,∀ᶠ n:ℕ in atTop,
      actualCoreMatrix (S:=S) D u v (spaceRay n+x)=⟪w,S.move (spaceRay n+x) (D X.fields.vacuum:H)⟫_ℂ:=by
  unfold ContinuumFields.generated at hv
  induction hv using Submodule.span_induction with
  | mem v hv=>
    obtain ⟨l,rfl⟩:=hv
    exact ⟨((actualLocalWordCore X l).back u:H),actualCoreMatrix_far X D hLocal u l⟩
  | zero=>exact ⟨0,fun _=>Eventually.of_forall fun _=>by simp [actualCoreMatrix]⟩
  | add a b _ _ ha hb=>
    obtain ⟨wa,ha⟩:=ha
    obtain ⟨wb,hb⟩:=hb
    refine ⟨wa+wb,fun x=>?_⟩
    filter_upwards [ha x,hb x] with n hn hn'
    unfold actualCoreMatrix at hn hn' ⊢
    rw [map_add,Submodule.coe_add,inner_add_right,hn,hn',inner_add_left]
  | smul c a _ ha=>
    obtain ⟨wa,ha⟩:=ha
    refine ⟨star c • wa,fun x=>?_⟩
    filter_upwards [ha x] with n hn
    unfold actualCoreMatrix at hn ⊢
    rw [map_smul,Submodule.coe_smul_of_tower,inner_smul_right,hn,inner_smul_left]
    change c*_=star (star c)*_
    rw [star_star]
variable (hD:ActualSeminormRegular S D)
omit [CompleteSpace H] in
include hD in
theorem actualCoreMatrix_regular (u v:S.resolution.smooth):
    RegularBand (actualCoreMatrix (S:=S) D u v):=by
  obtain ⟨m,C,hC,h⟩:=ActualSeminormRegular.shift_bound S hD
  refine ⟨continuous_const.inner (ActualSeminormRegular.shift_cont S hD v),‖u‖*(C*S.resolution.pieces.p m v),fun x=>?_⟩
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h x v) (norm_nonneg _))

include hD hLocal in
theorem actualCoreMatrix_excludes (h0:⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ=0)
    (g:𝓢(Momentum,ℂ)) (τ:ℝ) (u v:S.resolution.smooth):
    ExcludesConstant (spaceSmear g (actualCoreMatrix (S:=S) D u v) τ):=by
  obtain ⟨m,C,hC,hBound⟩:=ActualSeminormRegular.shift_bound S hD
  obtain ⟨a,ha⟩:=X.cyclic v m
  let δ (n:ℕ):=‖u‖*(C*S.resolution.pieces.p m ((a n).val-v))
  have hδ:Tendsto δ atTop (𝓝 0):=by simpa [δ] using (ha.const_mul C).const_mul ‖u‖
  refine ExcludesConstant.limit (B:=fun n=>spaceSmear g (actualCoreMatrix (S:=S) D u (a n).val) τ)
    (δ:=fun n=>(∫ y,‖g y‖)*δ n) ?_ (by simpa using hδ.const_mul (∫ y,‖g y‖)) ?_
  · intro n
    obtain ⟨w,hw⟩:=actualCoreMatrix_farGenerated X D hLocal u (a n).val (a n).property
    exact actualFarSmear_excludes X.translations (actualCoreMatrix_regular D hD u (a n).val) (D X.fields.vacuum:H) w
      h0 hw S.move_strong g τ
  · intro n x
    unfold spaceSmear
    rw [←integral_sub (spaceSmear_int (actualCoreMatrix_regular D hD u (a n).val) τ g x)
      (spaceSmear_int (actualCoreMatrix_regular D hD u v) τ g x)]
    simp_rw [←mul_sub]
    apply convolution_L1 volume _ g.integrable
    intro y
    unfold actualCoreMatrix δ
    rw [←inner_sub_right,←Submodule.coe_sub,←map_sub]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBound _ _) (norm_nonneg _))

#print axioms XuGap.actualCoreMatrix_far
#print axioms XuGap.actualCoreMatrix_farGenerated
#print axioms XuGap.actualCoreMatrix_regular
#print axioms XuGap.actualCoreMatrix_excludes
end XuGap
