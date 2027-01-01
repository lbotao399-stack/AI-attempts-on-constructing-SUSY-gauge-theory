import ActualOldRawFiniteColorTensorPureLabel432
import ReadingFit.Tests

/-! Actual positive ReadingFit field spaces are the homogeneous
submodules of the exact existing target Label, not free abstract
coordinate spaces. Spin action is exactly original lQuarter. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01
namespace WeightTurn

def actualOldPureLabelSpace432(k:ℕ):Submodule ℂ Label where
  carrier:={v|PureWeight k v}
  zero_mem':=by simp [PureWeight]
  add_mem':=by
    intro v w hv hw
    change part k (v+w)=v+w
    rw [map_add,show part k v=v from hv,show part k w=w from hw]
  smul_mem':=by
    intro c v hv
    change part k (c • v)=c • v
    rw [map_smul,show part k v=v from hv]

def actualOldPureLabelSpin432(k:ℕ):Module.End ℂ (actualOldPureLabelSpace432 k):=
  (lQuarter.comp (actualOldPureLabelSpace432 k).subtype).codRestrict
    (actualOldPureLabelSpace432 k) (fun v=>PureWeight.phase v.property)

theorem actualOldPureLabelSpin_exact432(k:ℕ)(v:actualOldPureLabelSpace432 k):
    (actualOldPureLabelSpin432 k v:Label)=lQuarter v:=rfl

theorem actualOldPureLabelPart432(k:ℕ)(v:Label):part k v∈actualOldPureLabelSpace432 k:=
  homogeneous_part k v

def actualOldPureLabelPartMap432(k:ℕ):Label→ₗ[ℂ]actualOldPureLabelSpace432 k:=
  (part k).codRestrict _ (actualOldPureLabelPart432 k)

/-- The literal finite type-polynomial produced by the actual
polarized reading lands in the actual homogeneous menu space. -/
variable {I:Type*}[Fintype I]
def actualOldRawFiniteColorTensorMenu432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ)(k:ℕ)
    (hm:∀i,0<m i)
    (hw:∀i,∀c:Fin (m i)→Fin 3,wordWeight (List.ofFn fun j=>(f i j,c j))=k)
    (ha:∀i,∀u:SU2,∀d:Fin (m i)→Fin 3,
      (∑c,a i c*(∏j,(adjColor u (c j) (d j):ℂ)))=a i d):
    actualOldPureLabelSpace432 k:=
  ⟨actualOldRawFiniteColorTensorLabel432 m f a k hm (fun i c=>(hw i c).le) ha,
    actualOldRawFiniteColorTensorLabel_pure432 m f a k hm hw ha⟩

theorem actualOldRawFiniteColorTensorMenu_exact432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ)(k:ℕ)
    (hm:∀i,0<m i)
    (hw:∀i,∀c:Fin (m i)→Fin 3,wordWeight (List.ofFn fun j=>(f i j,c j))=k)
    (ha:∀i,∀u:SU2,∀d:Fin (m i)→Fin 3,
      (∑c,a i c*(∏j,(adjColor u (c j) (d j):ℂ)))=a i d):
    ((actualOldRawFiniteColorTensorMenu432 m f a k hm hw ha:Label):Classical)=
      classicalZero.mkQ (actualOldRawFiniteColorTensor432 m f a):=rfl

end WeightTurn
