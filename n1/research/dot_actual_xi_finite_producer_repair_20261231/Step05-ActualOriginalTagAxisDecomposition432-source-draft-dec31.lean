import OriginalActualRepairSignedTagGroup851
import OriginalActualRepairInstructionRoster851

/-! Actual centralizer group tags carry an exact signed permutation
and charge bit. Source leaf for normalizing the finite original ξ
record by its actual central auxiliary mark. Not a finite color
enumeration or cell constructor yet. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

def actualTagAxisAt432 (f:PhysicalSignedTagGroup)(j:Fin 4):OrientedAxis:=
  f.1.val (j,false)

theorem actualTagOpposite432 (f:PhysicalSignedTagGroup)(j:Fin 4):
    f.1.val (j,true)=oppositeAxis (actualTagAxisAt432 f j):=by
  have hm:f.1.val∈axisSymmetryGroup:=f.1.property
  have hc:oppositeAxis*f.1.val=f.1.val*oppositeAxis:=
    (Subgroup.mem_centralizer_iff.mp hm) oppositeAxis (by simp [axisSymmetryGroup])
  have hh:=congrArg (fun q:Equiv.Perm OrientedAxis=>q (j,false)) hc
  exact hh.symm

theorem actualTagAxisInjective432 (f:PhysicalSignedTagGroup):
    Function.Injective (fun j=>(actualTagAxisAt432 f j).1):=by
  intro i j h
  by_cases hs:(actualTagAxisAt432 f i).2=(actualTagAxisAt432 f j).2
  · have he:actualTagAxisAt432 f i=actualTagAxisAt432 f j:=Prod.ext h hs
    have hh:=f.1.val.injective he
    exact congrArg Prod.fst hh
  · have hn:(actualTagAxisAt432 f i).2= !(actualTagAxisAt432 f j).2:=by
      cases a:(actualTagAxisAt432 f i).2 <;>
        cases b:(actualTagAxisAt432 f j).2 <;> simp_all
    have he:actualTagAxisAt432 f i=oppositeAxis (actualTagAxisAt432 f j):=
      Prod.ext h hn
    rw [←actualTagOpposite432] at he
    have hh:=f.1.val.injective he
    have hbad:=congrArg Prod.snd hh
    simp at hbad

def actualTagAxisPerm432 (f:PhysicalSignedTagGroup):Equiv.Perm (Fin 4):=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (actualTagAxisInjective432 f))

def actualTagAxisSign432 (f:PhysicalSignedTagGroup)(j:Fin 4):Bool:=
  (actualTagAxisAt432 f j).2

theorem actualTagAxisPerm_eq432 (f:PhysicalSignedTagGroup):
    axisPerm (actualTagAxisPerm432 f) (actualTagAxisSign432 f)=f.1.val:=by
  ext a
  obtain ⟨j,b⟩:=a
  cases b
  · simp [axisPerm,actualTagAxisPerm432,actualTagAxisSign432,actualTagAxisAt432]
  · rw [actualTagOpposite432]
    simp [axisPerm,actualTagAxisPerm432,actualTagAxisSign432,actualTagAxisAt432,oppositeAxis]

theorem actualTagDecompose432 (f:PhysicalSignedTagGroup):
    actualSignedTag (actualTagAxisPerm432 f) (actualTagAxisSign432 f) f.2=f:=by
  apply Prod.ext
  · apply Subtype.ext
    exact actualTagAxisPerm_eq432 f
  · rfl

/-- Forward physical signed-coordinate map is the inverse of
signedAxis's pullback for this exact tag. -/
def actualTagForward432 (f:PhysicalSignedTagGroup)(v:Index):Index:=
  signedInverse (actualTagAxisPerm432 f) (actualTagAxisSign432 f) v

end
end XuGap.ActualRepairInstructionOrbit851
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

theorem actualTagForward_at432 (f:PhysicalSignedTagGroup)(v:Index)(j:Fin 4):
    actualTagForward432 f v (actualTagAxisPerm432 f j)=
      if actualTagAxisSign432 f j then -v j else v j:=by
  simp [actualTagForward432,signedInverse]

/-- The forward oriented-axis action, including the true charge bit,
is a homomorphism on the coordinate part. -/
theorem actualTagAxisValue432 (f:PhysicalSignedTagGroup)(j:Fin 4)(b:Bool):
    f.1.val (j,b)=(actualTagAxisPerm432 f j,
      if b then !(actualTagAxisSign432 f j) else actualTagAxisSign432 f j):=by
  rw [←actualTagAxisPerm_eq432 f]
  cases b <;> cases hs:actualTagAxisSign432 f j <;> simp [axisPerm,hs]

theorem actualTagAxisPerm_mul432 (f g:PhysicalSignedTagGroup)(j:Fin 4):
    actualTagAxisPerm432 (f*g) j=actualTagAxisPerm432 f (actualTagAxisPerm432 g j):=by
  have h:=actualTagAxisValue432 (f*g) j false
  change f.1.val (g.1.val (j,false))=_ at h
  rw [actualTagAxisValue432 g,actualTagAxisValue432 f] at h
  exact (congrArg Prod.fst h).symm

theorem actualTagAxisSign_mul432 (f g:PhysicalSignedTagGroup)(j:Fin 4):
    actualTagAxisSign432 (f*g) j=
      if actualTagAxisSign432 g j then !(actualTagAxisSign432 f (actualTagAxisPerm432 g j))
      else actualTagAxisSign432 f (actualTagAxisPerm432 g j):=by
  have h:=actualTagAxisValue432 (f*g) j false
  change f.1.val (g.1.val (j,false))=_ at h
  rw [actualTagAxisValue432 g,actualTagAxisValue432 f] at h
  simpa using (congrArg Prod.snd h).symm

theorem actualTagForward_mul432 (f g:PhysicalSignedTagGroup)(v:Index):
    actualTagForward432 (f*g) v=actualTagForward432 f (actualTagForward432 g v):=by
  funext x
  let j:Fin 4:=(actualTagAxisPerm432 (f*g)).symm x
  have hx:actualTagAxisPerm432 (f*g) j=x:=Equiv.apply_symm_apply _ _
  rw [←hx,actualTagForward_at432,actualTagAxisSign_mul432,actualTagAxisPerm_mul432,
    actualTagForward_at432,actualTagForward_at432]
  cases hf:actualTagAxisSign432 f (actualTagAxisPerm432 g j) <;>
    cases hg:actualTagAxisSign432 g j <;> simp [hf,hg]

end
end XuGap.ActualRepairInstructionOrbit851

namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

def actualTagPullback432 (f:PhysicalSignedTagGroup)(v:Index):Index:=
  signedAxis (actualTagAxisPerm432 f) (actualTagAxisSign432 f) v

theorem actualTagForwardPullback432 (f:PhysicalSignedTagGroup)(v:Index):
    actualTagForward432 f (actualTagPullback432 f v)=v:=
  signedInverseLeft _ _ _

theorem actualTagPullbackForward432 (f:PhysicalSignedTagGroup)(v:Index):
    actualTagPullback432 f (actualTagForward432 f v)=v:=
  signedInverseRight _ _ _

theorem actualTagForward_injective432 (f:PhysicalSignedTagGroup):
    Function.Injective (actualTagForward432 f):=by
  intro u v h
  rw [←actualTagPullbackForward432 f u,←actualTagPullbackForward432 f v,h]

theorem actualTagForward_one432 (v:Index):actualTagForward432 1 v=v:=by
  have h:=actualTagForward_mul432 (1:PhysicalSignedTagGroup) 1
    (actualTagPullback432 1 v)
  simpa [actualTagForwardPullback432] using h.symm

theorem actualTagForward_inv432 (f:PhysicalSignedTagGroup)(v:Index):
    actualTagForward432 f⁻¹ v=actualTagPullback432 f v:=by
  apply actualTagForward_injective432 f
  rw [←actualTagForward_mul432,mul_inv_cancel,actualTagForward_one432,
    actualTagForwardPullback432]

theorem actualTagForward_between432 (fx fy:PhysicalSignedTagGroup)(v:Index):
    actualTagForward432 fy (actualTagPullback432 fx v)=
      actualTagPullback432 (fx*fy⁻¹) v:=by
  rw [←actualTagForward_inv432 fx,←actualTagForward_mul432,
    ←actualTagForward_inv432 (fx*fy⁻¹),mul_inv_rev,inv_inv]

end
end XuGap.ActualRepairInstructionOrbit851
