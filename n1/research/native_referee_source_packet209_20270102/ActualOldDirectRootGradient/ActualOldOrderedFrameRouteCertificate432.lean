import ActualProtectedRecordGeometryCore432
import ActualOldOriginalReverseRouteCore432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
theorem reverseGaugeRouteAppend (p q:List Step):
    reverseGaugeRoute (p++q)=reverseGaugeRoute q++reverseGaugeRoute p:=by
  induction p with
  | nil=>simp [reverseGaugeRoute]
  | cons s p ih=>simp [reverseGaugeRoute,ih,List.append_assoc]

theorem reverseGaugeRouteReplicate (k:ℕ)(s:Step):
    reverseGaugeRoute (List.replicate k s)=List.replicate k (reverseStep s):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [List.replicate_succ,reverseGaugeRoute,ih,List.replicate_succ']

theorem actualReverseAxisRoute (j:Fin 4)(z:ℤ):
    reverseGaugeRoute (axisRoute j z)=axisRoute j (-z):=by
  unfold axisRoute
  rw [reverseGaugeRouteReplicate]
  by_cases hz:z=0
  · subst z; simp
  · by_cases hn:z<0
    · have hp:¬ -z<0:=by omega
      simp [hn,hp,reverseStep,Int.natAbs_neg] <;> omega
    · have hp:-z<0:=by omega
      simp [hn,hp,reverseStep,Int.natAbs_neg] <;> omega

def reverseOrder4:FrameOrder:=
  (Equiv.swap (0:Fin 4) 3).trans (Equiv.swap (1:Fin 4) 2)
@[simp] theorem reverseOrder4_0:reverseOrder4 0=3:=by decide
@[simp] theorem reverseOrder4_1:reverseOrder4 1=2:=by decide
@[simp] theorem reverseOrder4_2:reverseOrder4 2=1:=by decide
@[simp] theorem reverseOrder4_3:reverseOrder4 3=0:=by decide

def actualReverseOrder (σ:FrameOrder):FrameOrder:=reverseOrder4.trans σ

theorem actualOrderedRouteReverse (σ:FrameOrder)(z:LiftVector):
    reverseGaugeRoute (actualOrderedLiftRoute σ z)=
      actualOrderedLiftRoute (actualReverseOrder σ) (-z):=by
  simp [actualOrderedLiftRoute,actualReverseOrder,reverseGaugeRouteAppend,
    actualReverseAxisRoute,List.append_assoc]

theorem actualOrderedRouteSelf (σ:FrameOrder):actualOrderedLiftRoute σ 0=[]:=by
  simp [actualOrderedLiftRoute,axisRoute]


variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
variable (W:ActualFramePairRoutes n I J)
structure ActualFrameRouteCertificate where
  preliminaryEnds:∀x,endSigned W.root (W.preliminary x)=W.site x
  pairEnds:∀x u o,endSigned (W.site x) (W.pair x u o)=W.site u
  reversePair:J≃J
  reversePaths:∀x u o,W.pair u x (reversePair o)=reverseGaugeRoute (W.pair x u o)
  selfPaths:∀x o,W.pair x x o=[]
  weightReverse:∀o,W.weight (reversePair o)=W.weight o
  weightNonneg:∀o,0≤W.weight o
  weightNormalized:∑o,W.weight o=1

def actualOrderedFrameRouteCertificate (root:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ActualFrameRouteCertificate (actualOrderedFrameTable root lift σ) where
  preliminaryEnds x:=actualOrderedRouteEndpoint root σ (lift x)
  pairEnds x u o:=actualOrderedRelativeEndpoint root o (lift x) (lift u)
  reversePair:=
    { toFun:=actualReverseOrder
      invFun:=actualReverseOrder
      left_inv:=by
        intro p; ext i; fin_cases i <;> simp [actualReverseOrder]
      right_inv:=by
        intro p; ext i; fin_cases i <;> simp [actualReverseOrder] }
  reversePaths x u o:=by
    change actualOrderedLiftRoute (actualReverseOrder o) (lift x-lift u)=
      reverseGaugeRoute (actualOrderedLiftRoute o (lift u-lift x))
    rw [actualOrderedRouteReverse]
    congr 1
    abel
  selfPaths x o:=by
    change actualOrderedLiftRoute o (lift x-lift x)=[]
    rw [sub_self,actualOrderedRouteSelf]
  weightReverse _:=rfl
  weightNonneg _:=by norm_num [actualOrderedFrameTable]
  weightNormalized:=by norm_num [actualOrderedFrameTable,Fintype.card_perm]


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrderedFrameRouteCertificate
