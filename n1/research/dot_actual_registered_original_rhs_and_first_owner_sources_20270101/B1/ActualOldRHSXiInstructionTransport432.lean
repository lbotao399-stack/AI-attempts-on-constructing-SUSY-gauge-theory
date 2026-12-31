import ActualOldRHSXiCycleFieldLaw432

/-! Literal full original displacement-field equivalence:
reindex actual bounded signed displacement labels, transport
each physical cycle and its true ordered start. Original
product weight remains exactly unchanged. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualRepairColorWord851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t:Site n)(R:ℕ)
local notation "E"=>actualOldXiDisplacementEquiv432 p e R
local notation "φ"=>actualOldXiAffineTorus432 p e t

def actualOldXiDisplacementFieldsPush432(a:DisplacementFields (n:=n) R):
    DisplacementFields (n:=n) R:=
  fun v' c k=>
    let v:=E.symm v'
    actualCycleColor v.val.val (a v) (φ.symm (cycleEquiv v'.val.val (c,k)))

def actualOldXiDisplacementFieldsUnpush432(b:DisplacementFields (n:=n) R):
    DisplacementFields (n:=n) R:=
  fun v c k=>actualCycleColor (E v).val.val (b (E v)) (φ (cycleEquiv v.val.val (c,k)))

theorem actualOldXiDisplacementFieldsPushRead432(a:DisplacementFields (n:=n) R)
    (v:RecordDisplacement R)(x:Site n):
    actualCycleColor (E v).val.val (actualOldXiDisplacementFieldsPush432 p e t R a (E v))
      (φ x)=actualCycleColor v.val.val (a v) x:=by
  unfold actualCycleColor actualOldXiDisplacementFieldsPush432
  simp [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

theorem actualOldXiDisplacementFieldsUnpushRead432(b:DisplacementFields (n:=n) R)
    (v:RecordDisplacement R)(x:Site n):
    actualCycleColor v.val.val (actualOldXiDisplacementFieldsUnpush432 p e t R b v) x=
      actualCycleColor (E v).val.val (b (E v)) (φ x):=by
  unfold actualCycleColor actualOldXiDisplacementFieldsUnpush432
  simp [Equiv.apply_symm_apply]

def actualOldXiDisplacementFieldsEquiv432:
    DisplacementFields (n:=n) R≃DisplacementFields (n:=n) R where
  toFun:=actualOldXiDisplacementFieldsPush432 p e t R
  invFun:=actualOldXiDisplacementFieldsUnpush432 p e t R
  left_inv a:=by
    funext v c k
    unfold actualOldXiDisplacementFieldsUnpush432
    rw [actualOldXiDisplacementFieldsPushRead432,actualCycleColorRead]
  right_inv b:=by
    funext v c k
    let v0:=E.symm v
    have hv:E v0=v:=E.apply_symm_apply v
    unfold actualOldXiDisplacementFieldsPush432
    rw [actualOldXiDisplacementFieldsUnpushRead432,Equiv.apply_symm_apply]
    simp [v0,hv,actualCycleColorRead]

theorem actualOldXiDisplacementFieldsPushLaw432(a:DisplacementFields (n:=n) R):
    allDisplacementLaw R (actualOldXiDisplacementFieldsPush432 p e t R a)=
      allDisplacementLaw R a:=by
  unfold allDisplacementLaw
  rw [←E.prod_comp]
  apply Finset.prod_congr rfl
  intro v _
  have he:actualOldXiDisplacementFieldsPush432 p e t R a (E v)=
      actualOldXiCycleColorsPush432 p e t v.val.val (a v):=by
    funext c k
    simp [actualOldXiDisplacementFieldsPush432,actualOldXiCycleColorsPush432,Equiv.symm_apply_apply]
  rw [he,actualOldXiCycleColorsPushLaw432]

variable {G:Type}[Group G][Fintype G]
local instance : NeZero (384*n):=⟨by have hh:=NeZero.ne n;omega⟩
def actualOldXiScaledMarksEquiv432(g:G):ScaledMarks n G≃ScaledMarks n G where
  toFun:=actualOldXiScaledMarksPush432 p e t g
  invFun m:=fun x=>g⁻¹*m (actualOldXiAffineTorus432 (n:=384*n) p e (fun j=>384*(t j).val) x)
  left_inv m:=by funext x;simp [actualOldXiScaledMarksPush432,mul_assoc]
  right_inv m:=by funext x;simp [actualOldXiScaledMarksPush432,mul_assoc]

def actualOldXiInstructionEquiv432(g:G):
    (DisplacementFields (n:=n) R×ScaledMarks n G)≃
      (DisplacementFields (n:=n) R×ScaledMarks n G):=
  Equiv.prodCongr (actualOldXiDisplacementFieldsEquiv432 p e t R)
    (actualOldXiScaledMarksEquiv432 p e t g)

theorem actualOldXiInstructionLaw432(g:G)(a:DisplacementFields (n:=n) R×ScaledMarks n G):
    instructionLaw R (actualOldXiInstructionEquiv432 p e t R g a)=instructionLaw R a:=by
  unfold instructionLaw actualOldXiInstructionEquiv432
  simp [actualOldXiDisplacementFieldsEquiv432,actualOldXiScaledMarksEquiv432,
    actualOldXiDisplacementFieldsPushLaw432,actualOldXiScaledMarksPushLaw432]

end
end XuGap.ActualRepairInstructionOrbit851
