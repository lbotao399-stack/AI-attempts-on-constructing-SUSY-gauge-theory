import XuGap.ActualGroundUnitaryExtensionGraph
import XuGap.ActualCommonGraphCorner
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hZ':ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=S.cut 0)
  (hComm':∀ l:List (ActualGroundAtom F),Commute (ContinuousLinearMap.adjoint Z) (actualGroundAtomCorner l))
  (hZE':S.cut 0 * ContinuousLinearMap.adjoint Z=ContinuousLinearMap.adjoint Z)

include hZE in
theorem actualGroundUnitaryExtend_vacuum:
    actualGroundUnitaryExtend Z hZ hComm hDense hGround F.vacuum=Z F.vacuum:=by
  have h:=actualGroundUnitaryExtend_column Z hZ hComm hDense hGround []
  rw [actualGroundAtomColumn_apply,actualGroundAtomColumn_apply,actualGroundAtomAct_nil] at h
  change actualGroundUnitaryExtend Z hZ hComm hDense hGround (S.cut 0 F.vacuum)=S.cut 0 (Z F.vacuum) at h
  rw [hGround,←ContinuousLinearMap.mul_apply,hZE] at h
  exact h

include hZE hTrans hZ' hComm' hZE' in
theorem actualGroundUnitaryExtend_restrict (v:H) (hv:S.cut 0 v=v):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround v=Z v:=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  have hX:=actualGroundUnitaryExtend_graph Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE'
  have hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ u:S.resolution.smooth,
      S.translate y (A.val.act u)=B.val.act (S.translate y u):=by
    intro y A
    obtain ⟨a,ha⟩:=actualGroundAtom_field_surjective F A
    refine ⟨(a.shift y).field,?_⟩
    intro u
    rw [←ha]
    exact hTrans a.i a.f a.compact y u
  let K:=Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l F.vacuum))
  have hK:↑K⊆{v:H|T v=Z v}:=by
    intro u hu
    change T u=Z u
    induction hu using Submodule.span_induction with
    | mem x hx=>
      obtain ⟨l,rfl⟩:=hx
      have hC:Commute T (actualGroundAtomCorner l):=
        actualCommonGraph_corner F hDense hGround hAtom T hX (l.map ActualGroundAtom.field)
      rw [←ContinuousLinearMap.mul_apply,hC.eq,ContinuousLinearMap.mul_apply,
        actualGroundUnitaryExtend_vacuum Z hZ hComm hDense hGround hZE,
        ←ContinuousLinearMap.mul_apply,←(hComm l).eq,ContinuousLinearMap.mul_apply]
    | zero=>simp
    | add a b _ _ ha hb=>simp [map_add,ha,hb]
    | smul c a _ ha=>simp [map_smul,ha]
  have hClosed:IsClosed {v:H|T v=Z v}:=isClosed_eq T.continuous Z.continuous
  have hm: v∈closure (↑K:Set H):=by
    change v∈closure (↑(Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l F.vacuum))):Set H)
    rw [actualGroundCorner_cyclic F hDense hGround]
    exact ⟨v,hv⟩
  exact closure_minimal hK hClosed hm

#print axioms XuGap.actualGroundUnitaryExtend_vacuum
#print axioms XuGap.actualGroundUnitaryExtend_restrict
end XuGap
