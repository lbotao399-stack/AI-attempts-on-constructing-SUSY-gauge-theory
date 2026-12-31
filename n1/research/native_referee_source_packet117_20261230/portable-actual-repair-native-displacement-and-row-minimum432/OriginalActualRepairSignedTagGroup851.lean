import OriginalActualRepairInstructionOrder851
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! Actual finite signed-coordinate symmetry group including the
charge bit, represented faithfully on the eight oriented coordinate
labels by commuting with the opposite-direction involution.
Identity symmetry implies the actual signed lattice action is identity. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

abbrev OrientedAxis:=Fin 4×Bool

def oppositeAxis : Equiv.Perm OrientedAxis where
  toFun x:=(x.1,!x.2)
  invFun x:=(x.1,!x.2)
  left_inv x:=by rcases x with ⟨j,b⟩;cases b <;> rfl
  right_inv x:=by rcases x with ⟨j,b⟩;cases b <;> rfl

def axisPerm (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool):Equiv.Perm OrientedAxis where
  toFun a:=(p a.1,if e a.1 then !a.2 else a.2)
  invFun a:=(p.symm a.1,if e (p.symm a.1) then !a.2 else a.2)
  left_inv a:=by
    rcases a with ⟨j,b⟩
    apply Prod.ext
    · simp
    · simp only [Equiv.symm_apply_apply]
      by_cases h:e j <;> cases b <;> simp [h]
  right_inv a:=by
    rcases a with ⟨j,b⟩
    apply Prod.ext
    · simp
    · by_cases h:e (p.symm j) <;> cases b <;> simp [h]

def axisSymmetryGroup:Subgroup (Equiv.Perm OrientedAxis):=
  Subgroup.centralizer {oppositeAxis}

abbrev PhysicalSignedTagGroup:=axisSymmetryGroup×Multiplicative (ZMod 2)

theorem axisPermCommutes (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool):
    axisPerm p e*oppositeAxis=oppositeAxis*axisPerm p e:=by
  apply Equiv.ext
  intro a
  rcases a with ⟨j,b⟩
  change (p j,if e j then !!b else !b)=(p j,!(if e j then !b else b))
  by_cases h:e j <;> cases b <;> simp [h]

theorem axisPermMem (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool):
    axisPerm p e∈axisSymmetryGroup:=by
  unfold axisSymmetryGroup
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  have hg0:g=oppositeAxis:=Set.mem_singleton_iff.mp hg
  subst g
  exact (axisPermCommutes p e).symm

def actualSignedTag (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(c:Multiplicative (ZMod 2)):PhysicalSignedTagGroup:=
  (⟨axisPerm p e,axisPermMem p e⟩,c)

theorem actualSignedTagIdentity (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(c:Multiplicative (ZMod 2))
    (h:actualSignedTag p e c=1)(v:Index):signedAxis p e v=v:=by
  have hh:axisPerm p e=1:=congrArg (fun g:PhysicalSignedTagGroup=>g.1.val) h
  funext j
  have hj:=congrArg (fun g:Equiv.Perm OrientedAxis=>g (j,false)) hh
  change (p j,if e j then true else false)=(j,false) at hj
  have hp:p j=j:=congrArg Prod.fst hj
  have he:e j=false:=by
    have he0:=congrArg Prod.snd hj
    change (if e j then true else false)=false at he0
    cases h:e j <;> simp_all
  change (if e j then -(v (p j)) else v (p j))=v j
  simp [hp,he]

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.axisPermCommutes
#print axioms XuGap.ActualRepairInstructionOrbit851.axisPermMem
#print axioms XuGap.ActualRepairInstructionOrbit851.actualSignedTagIdentity
