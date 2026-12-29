import XuGap.ActualGroundUnitaryExtensionAdjoint
import XuGap.ActualCommonGraphWordGround
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZ':ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=S.cut 0)
  (hComm':∀ l:List (ActualGroundAtom F),Commute (ContinuousLinearMap.adjoint Z) (actualGroundAtomCorner l))

theorem actualGroundUnitaryExtend_adjoint:
    ContinuousLinearMap.adjoint (actualGroundUnitaryExtend Z hZ hComm hDense hGround)=
    actualGroundUnitaryExtend (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround:=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  let T':=actualGroundUnitaryExtend (ContinuousLinearMap.adjoint Z) hZ' hComm' hDense hGround
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  have hcol (l:List (F.fields univ)) : ∃ q:List (ActualGroundAtom F),
      actualGroundAtomColumn q F.vacuum=(F.word l:H):=by
    obtain ⟨q,hq⟩:=actualGroundAtom_word_surjective F l
    refine ⟨q,?_⟩
    rw [actualGroundAtomColumn_apply,hinc,actualGroundAtomAct,hq,actualSectorsWord_vacuum]
  have hw(q:List (F.fields univ)): ContinuousLinearMap.adjoint T (F.word q:H)=T' (F.word q:H):=by
    apply sub_eq_zero.mp
    apply actualSectorsWord_innerDetect F hDense
    intro l
    obtain ⟨a,ha⟩:=hcol l
    obtain ⟨b,hb⟩:=hcol q
    rw [inner_sub_right,←ha,←hb,ContinuousLinearMap.adjoint_inner_right]
    exact sub_eq_zero.mpr (actualGroundUnitaryExtend_adjPair Z hZ hComm hDense hGround hZ' hComm' a b)
  apply ContinuousLinearMap.ext
  intro v
  have he:(fun v:H=>ContinuousLinearMap.adjoint T v)=fun v:H=>T' v:=by
    apply Continuous.ext_on hDense (ContinuousLinearMap.adjoint T).continuous T'.continuous
    rintro _ ⟨w,hw',rfl⟩
    change ContinuousLinearMap.adjoint T (w:H)=T' (w:H)
    induction hw' using Submodule.span_induction with
    | mem x hx=>obtain ⟨l,rfl⟩:=hx; exact hw l
    | zero=>simp
    | add a b _ _ ha hb=>simp [Submodule.coe_add,map_add,ha,hb]
    | smul c a _ ha=>simp [Submodule.coe_smul,map_smul,ha]
  exact congrFun he v

#print axioms XuGap.actualGroundUnitaryExtend_adjoint
end XuGap
