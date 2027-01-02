import Step05ActualNativeAffineLiftedAppend432
import ActualOldOrderedFrameRouteCertificate432

/-! Original all-24 FrameOrder ordered route: the local lifted affine
cross term cancels with the reversed axis order at the same endpoints. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

def actualLiftedAffineCross432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)(z:LiftVector)(i j:Fin 4):ℝ :=
  (z j:ℝ)*((c/2)*(z i:ℝ)*b i j)

theorem actualOrderedFrameAffineWord432 (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x z:LiftVector)(σ:FrameOrder):
    actualLiftedAffineWord432 b c x (actualOrderedLiftRoute σ z)=
      (∑i:Fin 4,(z i:ℝ)*firstLiftedAffine432 b c x i)+
        actualLiftedAffineCross432 b c z (σ 0) (σ 1)+
        actualLiftedAffineCross432 b c z (σ 0) (σ 2)+
        actualLiftedAffineCross432 b c z (σ 0) (σ 3)+
        actualLiftedAffineCross432 b c z (σ 1) (σ 2)+
        actualLiftedAffineCross432 b c z (σ 1) (σ 3)+
        actualLiftedAffineCross432 b c z (σ 2) (σ 3):=by
  unfold actualOrderedLiftRoute
  simp only [List.append_assoc,actualLiftedAffineWordAppend432,
    actualLiftedAffineAxisRoute432 b hdiag,axisRoute_net]
  simp only [actualLiftedAffineShift432,actualLiftedAffineCross432]
  rw [←Equiv.sum_comp σ (fun i:Fin 4=>(z i:ℝ)*firstLiftedAffine432 b c x i)]
  rw [Fin.sum_univ_four]
  ring

theorem actualOrderedFrameAffineReverseMean432(b:Fin 4→Fin 4→ℝ)
    (hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)
    (c:ℝ)(x z:LiftVector)(σ:FrameOrder):
    actualLiftedAffineWord432 b c x (actualOrderedLiftRoute σ z)+
      actualLiftedAffineWord432 b c x (actualOrderedLiftRoute (actualReverseOrder σ) z)=
      2*(∑i:Fin 4,(z i:ℝ)*firstLiftedAffine432 b c x i):=by
  rw [actualOrderedFrameAffineWord432 b hdiag,actualOrderedFrameAffineWord432 b hdiag]
  simp only [actualReverseOrder,Equiv.trans_apply,reverseOrder4_0,reverseOrder4_1,
    reverseOrder4_2,reverseOrder4_3,actualLiftedAffineCross432]
  rw [hskew (σ 3) (σ 2),hskew (σ 3) (σ 1),hskew (σ 3) (σ 0),
    hskew (σ 2) (σ 1),hskew (σ 2) (σ 0),hskew (σ 1) (σ 0)]
  ring

def actualFrameOrderReverseEquiv432:FrameOrder≃FrameOrder where
  toFun:=actualReverseOrder
  invFun:=actualReverseOrder
  left_inv σ:=by ext i;fin_cases i <;> simp [actualReverseOrder]
  right_inv σ:=by ext i;fin_cases i <;> simp [actualReverseOrder]

theorem actualOrderedFrameAffineMean432(b:Fin 4→Fin 4→ℝ)
    (hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)
    (c:ℝ)(x z:LiftVector):
    (∑σ:FrameOrder,actualLiftedAffineWord432 b c x (actualOrderedLiftRoute σ z))/
      (Fintype.card FrameOrder:ℝ)=∑i:Fin 4,(z i:ℝ)*firstLiftedAffine432 b c x i:=by
  have h:=Equiv.sum_comp actualFrameOrderReverseEquiv432
    (fun σ:FrameOrder=>actualLiftedAffineWord432 b c x (actualOrderedLiftRoute σ z))
  change (∑σ:FrameOrder,actualLiftedAffineWord432 b c x (actualOrderedLiftRoute (actualReverseOrder σ) z))=
    _ at h
  have hh:=Finset.sum_congr (s₁:=(Finset.univ:Finset FrameOrder)) rfl
    (fun σ _=>actualOrderedFrameAffineReverseMean432 b hdiag hskew c x z σ)
  rw [Finset.sum_add_distrib,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hc:(Fintype.card FrameOrder:ℝ)≠0:=by exact_mod_cast (Fintype.card_ne_zero (α:=FrameOrder))
  apply (div_eq_iff hc).2
  nlinarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrderedFrameAffineMean432
