import XuGap.ActualFarSmear
import XuGap.CoreShift
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (D:Module.End ℂ S.resolution.smooth)
def actualLocalWordCore (l:List (X.fields.fields univ)):CoreField S.resolution.smooth:=
  match l with
  | []=>⟨1,1,by intro u v;rfl⟩
  | A::l=>A.val.product (actualLocalWordCore l)
theorem actualLocalWordCore_act (l:List (X.fields.fields univ)):
    (actualLocalWordCore X l).act X.fields.vacuum=X.fields.word l:=by
  induction l with
  | nil=>rfl
  | cons A l ih=>
    change A.val.act ((actualLocalWordCore X l).act X.fields.vacuum)=A.val.act (X.fields.word l)
    rw [ih]
variable (hLocal:∀ A∈X.fields.fields univ,∀ x:Momentum,∀ᶠ n:ℕ in atTop,
    Commute (S.shiftCore (spaceRay n+x) D) A.act)
include hLocal in
theorem actualLocalWordCore_far (l:List (X.fields.fields univ)) (x:Momentum):
    ∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) D) (actualLocalWordCore X l).act:=by
  induction l with
  | nil=>exact Eventually.of_forall fun _=>Commute.one_right _
  | cons A l ih=>
    filter_upwards [hLocal A.val A.property x,ih] with n hA hl
    exact hA.mul_right hl

theorem actualCenteredCore_shiftVacuum (x:Momentum):
    (S.shiftCore x D X.fields.vacuum:H)=S.move x (D X.fields.vacuum:H):=by
  change S.move x (D (S.translate (-x) X.fields.vacuum):H)=_
  have h:(S.translate (-x) X.fields.vacuum)=X.fields.vacuum:=Subtype.ext
    (S.fixed_of_ground X.ground (splitPosition (-x)))
  rw [h]

include hLocal in
theorem actualLocalWordCore_farScalar (F:PointForm S.resolution.pieces)
    (hF:∀ x u v,F.read x u v=⟪(u:H),(S.shiftCore x D v:H)⟫_ℂ)
    (u:S.resolution.smooth) (l:List (X.fields.fields univ)) (x:Momentum):
    ∀ᶠ n:ℕ in atTop,F.read (spaceRay n+x) u (X.fields.word l)=
      ⟪((actualLocalWordCore X l).back u:H),S.move (spaceRay n+x) (D X.fields.vacuum:H)⟫_ℂ:=by
  filter_upwards [actualLocalWordCore_far X D hLocal l x] with n hn
  rw [hF,←actualLocalWordCore_act]
  have he:=congrArg (fun W:Module.End ℂ S.resolution.smooth=>W X.fields.vacuum) hn.eq
  change S.shiftCore (spaceRay n+x) D ((actualLocalWordCore X l).act X.fields.vacuum)=
    (actualLocalWordCore X l).act (S.shiftCore (spaceRay n+x) D X.fields.vacuum) at he
  rw [he]
  have hb:⟪((actualLocalWordCore X l).back u:H),(S.shiftCore (spaceRay n+x) D X.fields.vacuum:H)⟫_ℂ=
    ⟪(u:H),((actualLocalWordCore X l).act (S.shiftCore (spaceRay n+x) D X.fields.vacuum):H)⟫_ℂ:=
    (actualLocalWordCore X l).reverse.formal u _
  rw [←hb,actualCenteredCore_shiftVacuum]

#print axioms XuGap.actualLocalWordCore_act
#print axioms XuGap.actualLocalWordCore_far
#print axioms XuGap.actualCenteredCore_shiftVacuum
#print axioms XuGap.actualLocalWordCore_farScalar
end XuGap
