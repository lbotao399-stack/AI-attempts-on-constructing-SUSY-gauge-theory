import WeightTurn.Assemble
import ActualOldRawFiniteColorTensorLabel432

/-! Literal homogeneous finite colour tensor representative
lies in the actual canonical physical pure-weight space, not
merely the target filtered Label.dim. Uses the exact existing
WeightTurn.piece_word / part at_rep; no new lift. -/
noncomputable section
open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace WeightTurn
variable {n:ℕ}

theorem actualOldRawColorTensor_piece432(f:Fin n→Letter)(a:(Fin n→Fin 3)→ℂ)(k:ℕ)
    (hw:∀c:Fin n→Fin 3,wordWeight (List.ofFn fun i=>(f i,c i))=k):
    piece k (actualOldRawColorTensor432 f a)=actualOldRawColorTensor432 f a:=by
  unfold actualOldRawColorTensor432 actualOldRawColorWord432
  simp only [map_sum,map_smul,piece_word,hw,if_true]

variable {I:Type*}[Fintype I]
theorem actualOldRawFiniteColorTensor_piece432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ)(k:ℕ)
    (hw:∀i,∀c:Fin (m i)→Fin 3,wordWeight (List.ofFn fun j=>(f i j,c j))=k):
    piece k (actualOldRawFiniteColorTensor432 m f a)=actualOldRawFiniteColorTensor432 m f a:=by
  unfold actualOldRawFiniteColorTensor432
  simp only [map_sum,actualOldRawColorTensor_piece432 _ _ k (hw _)]

theorem actualOldRawFiniteColorTensorLabel_pure432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ)(k:ℕ)
    (hm:∀i,0<m i)
    (hw:∀i,∀c:Fin (m i)→Fin 3,wordWeight (List.ofFn fun j=>(f i j,c j))=k)
    (ha:∀i,∀u:SU2,∀d:Fin (m i)→Fin 3,
      (∑c,a i c*(∏j,(adjColor u (c j) (d j):ℂ)))=a i d):
    PureWeight k (actualOldRawFiniteColorTensorLabel432 m f a k hm (fun i c=>(hw i c).le) ha):=by
  change part k _=_
  apply Subtype.ext
  rw [at_rep k (rfl: (actualOldRawFiniteColorTensorLabel432 m f a k hm (fun i c=>(hw i c).le) ha).val=
    classicalZero.mkQ (actualOldRawFiniteColorTensor432 m f a)),
    actualOldRawFiniteColorTensor_piece432 m f a k hw]
  rfl

end WeightTurn
