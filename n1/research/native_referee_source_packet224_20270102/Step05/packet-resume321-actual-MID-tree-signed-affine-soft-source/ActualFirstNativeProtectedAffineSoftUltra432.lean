import ActualFirstNativeHardQ1Ultra432
import Step05ActualNativeFirstLiftedAffineMean432
import ActualFirstNativeLocalAffineCoverUltra432
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! ActualFirstNativeAffineDescriptorThin432 exact physical affine source -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]
abbrev RawTopNativePhysicalDescriptor432(n:ℕ):=Link n×Bool
local notation "Desc"=>RawTopNativePhysicalDescriptor432 n
def rawTopNativeStepDescriptor432(x:Site n)(s:Step):Desc:=
  match s with
  | .inl j=>((x,j),true)
  | .inr j=>((retreat x j,j),false)

def rawTopNativePathDescriptors432(x:Site n):List Step→List Desc
  | []=>[]
  | s::p=>rawTopNativeStepDescriptor432 x s::rawTopNativePathDescriptors432 (stepEnd x s) p

abbrev RawTopNativeLiftedDescriptor432:Type:=(LiftVector×Fin 4)×Bool

def rawTopNativeLiftedStepEnd432(x:LiftVector)(s:Step):LiftVector:=fun k=>x k+signedNet [s] k

def rawTopNativeLiftedStepDescriptor432(x:LiftVector)(s:Step):RawTopNativeLiftedDescriptor432:=
  match s with
  | .inl j=>((x,j),true)
  | .inr j=>((rawTopNativeLiftedStepEnd432 x s,j),false)

def rawTopNativeLiftedPathDescriptors432(x:LiftVector):List Step→List RawTopNativeLiftedDescriptor432
  | []=>[]
  | s::p=>rawTopNativeLiftedStepDescriptor432 x s::rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedStepEnd432 x s) p

variable {n:ℕ}[NeZero n]
def rawTopNativePeriodizeLiftDescriptor432(d:RawTopNativeLiftedDescriptor432):RawTopNativePhysicalDescriptor432 n:=
  ((rawTopNativePeriodizeLiftSite432 d.1.1,d.1.2),d.2)

theorem rawTopNativePeriodizedStepEnd432(x:LiftVector)(s:Step):
    rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedStepEnd432 x s)=
      stepEnd (rawTopNativePeriodizeLiftSite432 (n:=n) x) s:=by
  have he:actualA0OriginalNativeSiteCoord432 (rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedStepEnd432 x s))=
      actualA0OriginalNativeSiteCoord432 (stepEnd (rawTopNativePeriodizeLiftSite432 (n:=n) x) s):=by
    funext k
    rw [actualA0OriginalNativeStepCoord432]
    simp only [rawTopNativePeriodizeLiftSite432,actualA0OriginalNativeCoordSite432,rawTopNativeLiftedStepEnd432,Int.cast_add]
  simpa only [actualA0OriginalNativeSiteCoordInv432] using congrArg actualA0OriginalNativeSiteOfCoord432 he

theorem rawTopNativePeriodizedStepDescriptor432(x:LiftVector)(s:Step):
    rawTopNativePeriodizeLiftDescriptor432 (n:=n) (rawTopNativeLiftedStepDescriptor432 x s)=
      rawTopNativeStepDescriptor432 (rawTopNativePeriodizeLiftSite432 (n:=n) x) s:=by
  cases s with
  | inl j=>rfl
  | inr j=>
    change (((rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedStepEnd432 x (.inr j))),j),false)=
      ((retreat (rawTopNativePeriodizeLiftSite432 (n:=n) x) j,j),false)
    rw [rawTopNativePeriodizedStepEnd432]
    rfl

theorem rawTopNativePeriodizedPathDescriptors432(x:LiftVector)(p:List Step):
    (rawTopNativeLiftedPathDescriptors432 x p).map (rawTopNativePeriodizeLiftDescriptor432 (n:=n))=
      rawTopNativePathDescriptors432 (rawTopNativePeriodizeLiftSite432 (n:=n) x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [rawTopNativeLiftedPathDescriptors432,List.map_cons,rawTopNativePathDescriptors432]
    rw [rawTopNativePeriodizedStepDescriptor432,ih,rawTopNativePeriodizedStepEnd432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizedStepEnd432
#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizedPathDescriptors432

/-! Step05ActualNativeAffineLiftedAxis432 exact physical affine source -/

/-! Actual lifted signed stored path integral of the local affine field.
The negative step reads the true predecessor. No global periodic affine potential. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

def actualLiftedAffineRead432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)
    (d:RawTopNativeLiftedDescriptor432):ℝ :=
  (if d.2 then 1 else -1)*firstLiftedAffine432 b c d.1.1 d.1.2

def actualLiftedAffineWord432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)(x:LiftVector)(p:List Step):ℝ :=
  ((rawTopNativeLiftedPathDescriptors432 x p).map (actualLiftedAffineRead432 b c)).sum

theorem actualLiftedAffineShiftAxis432 (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(z:ℤ):
    firstLiftedAffine432 b c (fun j=>x j+if i=j then z else 0) i=
      firstLiftedAffine432 b c x i:=by
  unfold firstLiftedAffine432
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:i=j
  · subst j; simp [hdiag]
  · simp [h]

theorem actualLiftedAffineStepAxis432(b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(s:Bool):
    firstLiftedAffine432 b c (rawTopNativeLiftedStepEnd432 x (if s then .inl i else .inr i)) i=
      firstLiftedAffine432 b c x i:=by
  cases s
  · convert actualLiftedAffineShiftAxis432 b hdiag c x i (-1) using 2
    funext j
    by_cases h:i=j <;> simp [rawTopNativeLiftedStepEnd432,signedNet,List.count_cons,beq_iff_eq,h]
  · convert actualLiftedAffineShiftAxis432 b hdiag c x i 1 using 2
    funext j
    by_cases h:i=j <;> simp [rawTopNativeLiftedStepEnd432,signedNet,List.count_cons,beq_iff_eq,h]

theorem actualLiftedAffineRepeatAxis432 (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(s:Bool)(k:ℕ):
    actualLiftedAffineWord432 b c x (List.replicate k (if s then .inl i else .inr i))=
      (if s then (k:ℝ) else -(k:ℝ))*firstLiftedAffine432 b c x i:=by
  induction k generalizing x with
  | zero => simp [actualLiftedAffineWord432,rawTopNativeLiftedPathDescriptors432]
  | succ k ih =>
    rw [List.replicate_succ]
    change actualLiftedAffineRead432 b c
        (rawTopNativeLiftedStepDescriptor432 x (if s then .inl i else .inr i)) +
        actualLiftedAffineWord432 b c
          (rawTopNativeLiftedStepEnd432 x (if s then .inl i else .inr i))
          (List.replicate k (if s then .inl i else .inr i)) = _
    rw [ih,actualLiftedAffineStepAxis432 b hdiag]
    cases s
    · have hs:firstLiftedAffine432 b c (rawTopNativeLiftedStepEnd432 x (.inr i)) i=
          firstLiftedAffine432 b c x i:=actualLiftedAffineStepAxis432 b hdiag c x i false
      simp [actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432,hs]
      push_cast
      ring
    · simp [actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432]
      push_cast
      ring

theorem actualLiftedAffineAxisRoute432(b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)
    (c:ℝ)(x:LiftVector)(i:Fin 4)(z:ℤ):
    actualLiftedAffineWord432 b c x (axisRoute i z)=(z:ℝ)*firstLiftedAffine432 b c x i:=by
  by_cases h:z<0
  · have he:axisRoute i z=List.replicate z.natAbs (if false then Sum.inl i else Sum.inr i):=by
      simp [axisRoute,h]
    rw [he,actualLiftedAffineRepeatAxis432 b hdiag]
    simp only [Bool.false_eq_true,if_false]
    congr 1
    exact_mod_cast (show -(z.natAbs:ℤ)=z by omega)
  · have he:axisRoute i z=List.replicate z.natAbs (if true then Sum.inl i else Sum.inr i):=by
      simp [axisRoute,h]
    rw [he,actualLiftedAffineRepeatAxis432 b hdiag]
    simp only [if_true]
    congr 1
    have hz:(z.natAbs:ℤ)=z:=Int.natAbs_of_nonneg (le_of_not_gt h)
    exact (Int.cast_natCast (R:=ℝ) z.natAbs).symm.trans (congrArg (fun a:ℤ=>(a:ℝ)) hz)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLiftedAffineAxisRoute432

/-! Step05ActualNativeAffineLiftedAppend432 exact physical affine source -/

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

theorem actualLiftedAffineWordAppend432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)
    (x:LiftVector)(p q:List Step):
    actualLiftedAffineWord432 b c x (p++q)=actualLiftedAffineWord432 b c x p+
      actualLiftedAffineWord432 b c (fun j=>x j+signedNet p j) q:=by
  induction p generalizing x with
  | nil=>simp [actualLiftedAffineWord432,rawTopNativeLiftedPathDescriptors432,signedNet]
  | cons s p ih=>
    change actualLiftedAffineRead432 b c (rawTopNativeLiftedStepDescriptor432 x s)+
      actualLiftedAffineWord432 b c (rawTopNativeLiftedStepEnd432 x s) (p++q)=
      (actualLiftedAffineRead432 b c (rawTopNativeLiftedStepDescriptor432 x s)+
        actualLiftedAffineWord432 b c (rawTopNativeLiftedStepEnd432 x s) p)+
        actualLiftedAffineWord432 b c (fun j=>x j+signedNet (s::p) j) q
    rw [ih,add_assoc]
    congr 2
    apply congrArg (fun y:LiftVector=>actualLiftedAffineWord432 b c y q)
    funext j
    have h:=signedNet_append [s] p j
    change signedNet (s::p) j=signedNet [s] j+signedNet p j at h
    simp [rawTopNativeLiftedStepEnd432,h,add_assoc]

theorem actualLiftedAffineShift432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)(x:LiftVector)
    (i j:Fin 4)(z:ℤ):
    firstLiftedAffine432 b c (fun k=>x k+if j=k then z else 0) i=
      firstLiftedAffine432 b c x i+(c/2)*(z:ℝ)*b j i:=by
  unfold firstLiftedAffine432
  push_cast
  simp only [add_mul,Finset.sum_add_distrib,mul_add]
  -- The singleton displacement is the actual ordered-axis contribution.
  have he:(∑k:Fin 4,(if j=k then (z:ℝ) else 0)*b k i)=(z:ℝ)*b j i:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk;simp [Ne.symm hk]
    · simp
  rw [he]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLiftedAffineWordAppend432
#print axioms Step17Source.Occupied.Marked.actualLiftedAffineShift432

/-! Step05ActualNativeAffineWordPhysical432 exact physical affine source -/

/-! Physical finite-period reentry on the true stored lifted path.
Only the actual descriptor occurrences need agree with the affine source. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualLiftedAffinePhysicalWord432
    (a:Cochain n)(b:Fin 4→Fin 4→ℝ)(c:ℝ)(x:LiftVector)(p:List Step)
    (hRead:∀d∈rawTopNativeLiftedPathDescriptors432 x p,
      a ((rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1)=firstLiftedAffine432 b c d.1.1 d.1.2):
    sumSigned a (rawTopNativePeriodizeLiftSite432 (n:=n) x) p=
      actualLiftedAffineWord432 b c x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hHd:=hRead (rawTopNativeLiftedStepDescriptor432 x s) (by simp [rawTopNativeLiftedPathDescriptors432])
    have hTl:∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedStepEnd432 x s) p,
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=firstLiftedAffine432 b c d.1.1 d.1.2:=by
      intro d hd;exact hRead d (by simp [rawTopNativeLiftedPathDescriptors432,hd])
    change stepVal a (rawTopNativePeriodizeLiftSite432 (n:=n) x) s+
      sumSigned a (stepEnd (rawTopNativePeriodizeLiftSite432 (n:=n) x) s) p=
      actualLiftedAffineRead432 b c (rawTopNativeLiftedStepDescriptor432 x s)+
        actualLiftedAffineWord432 b c (rawTopNativeLiftedStepEnd432 x s) p
    rw [←rawTopNativePeriodizedStepEnd432,ih _ hTl]
    congr 1
    cases s with
    | inl j =>
      simpa [stepVal,actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432,
        rawTopNativePeriodizeLiftDescriptor432] using hHd
    | inr j =>
      have h:=congrArg Neg.neg hHd
      simpa [stepVal,actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432,
        rawTopNativePeriodizeLiftDescriptor432,rawTopNativePeriodizedStepEnd432,stepEnd] using h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLiftedAffinePhysicalWord432

/-! Step05ActualNativeAffinePeriodizedPathEnd432 exact physical affine source -/

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualAffinePeriodizedEndSigned432(x:LiftVector)(p:List Step):
    endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) x) p=
      rawTopNativePeriodizeLiftSite432 (n:=n) (fun j=>x j+signedNet p j):=by
  induction p generalizing x with
  | nil=>simp [endSigned,signedNet]
  | cons s p ih=>
    rw [endSigned,←rawTopNativePeriodizedStepEnd432,ih]
    congr 1
    funext j
    have h:=signedNet_append [s] p j
    change signedNet (s::p) j=signedNet [s] j+signedNet p j at h
    simp [rawTopNativeLiftedStepEnd432,h,add_assoc]

theorem actualAffinePeriodizedCanonicalEnd432(x z:LiftVector):
    endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) x) (canonicalRoute z)=
      rawTopNativePeriodizeLiftSite432 (n:=n) (x+z):=by
  rw [actualAffinePeriodizedEndSigned432]
  congr 1
  funext j
  simp [canonicalRoute_net,Pi.add_apply]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffinePeriodizedCanonicalEnd432

/-! Step05ActualNativeAffineOrderedFrame432 exact physical affine source -/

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

/-! Step05ActualNativeAffinePhysicalFrameZero432 exact physical affine source -/

/-! Literal old uniform unrooted frame response on the local affine
field. This is the order-averaged direct pair transport, not the based
log itself: preliminary terms are retained in the next receiver. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I][Nonempty I]

theorem actualAffineRadialContractZero432(b:Fin 4→Fin 4→ℝ)
    (hskew:∀i j,b i j= -b j i)(c:ℝ)(x:LiftVector):
    (∑i:Fin 4,(x i:ℝ)*firstLiftedAffine432 b c x i)=0:=by
  let T:=fun i j:Fin 4=>(x i:ℝ)*((c/2)*(x j:ℝ)*b j i)
  have hT:∀i j,T i j= -T j i:=by
    intro i j
    dsimp [T]
    rw [hskew j i]
    ring
  have he:(∑i:Fin 4,∑j:Fin 4,T i j)=-(∑i:Fin 4,∑j:Fin 4,T i j):=by
    conv_lhs=>rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hT j i
  have hz:(∑i:Fin 4,∑j:Fin 4,T i j)=0:=by linarith
  simpa only [firstLiftedAffine432,T,Finset.mul_sum,mul_assoc] using hz

theorem actualAffineCenteredPairMeanZero432(b:Fin 4→Fin 4→ℝ)
    (hskew:∀i j,b i j= -b j i)(c:ℝ)(lift:I→LiftVector)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)(x:I):
    (∑u:I,∑j:Fin 4,((lift u-lift x) j:ℝ)*
      firstLiftedAffine432 b c (lift x) j)=0:=by
  rw [Finset.sum_comm]
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,←Finset.sum_mul,
    hMean,zero_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_sub]
  simp_rw [mul_assoc]
  rw [Finset.sum_neg_distrib,←Finset.mul_sum,actualAffineRadialContractZero432 b hskew]
  ring

theorem actualAffinePhysicalFrameResponseZero432(a:Cochain n)(b:Fin 4→Fin 4→ℝ)
    (hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)(c:ℝ)
    (root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)
    (hSite:∀x,(actualOrderedFrameTable root lift σ).site x=
      rawTopNativePeriodizeLiftSite432 (n:=n) (lift x))
    (hRead:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432 (lift x) (actualOrderedLiftRoute o (lift u-lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (x:I):
    frameResponse (actualOrderedFrameTable root lift σ).site (actualOrderedFrameTable root lift σ).pair
      (actualOrderedFrameTable root lift σ).weight a x=0:=by
  unfold frameResponse
  rw [hSite x]
  simp only [actualOrderedFrameTable]
  have hW(u:I)(o:FrameOrder):
      sumSigned a (rawTopNativePeriodizeLiftSite432 (n:=n) (lift x)) (actualOrderedLiftRoute o (lift u-lift x))=
      actualLiftedAffineWord432 b c (lift x) (actualOrderedLiftRoute o (lift u-lift x)):=
      actualLiftedAffinePhysicalWord432 a b c _ _ (hRead x u o)
  simp_rw [hW]
  have hm(u:I): (1/24:ℝ)*(∑o:FrameOrder,
      actualLiftedAffineWord432 b c (lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (lift x) j:=by
    have he:=actualOrderedFrameAffineMean432 b hdiag hskew c (lift x) (lift u-lift x)
    norm_num [Fintype.card_perm,FrameOrder] at he
    simpa only [div_eq_mul_inv,one_mul,mul_comm,Pi.sub_apply,Int.cast_sub] using he
  have hm'(u:I):(∑o:FrameOrder,(1/24:ℝ)*
      actualLiftedAffineWord432 b c (lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (lift x) j:=by
    rw [←Finset.mul_sum,hm]
  simp_rw [hm']
  rw [actualAffineCenteredPairMeanZero432 b hskew c lift hMean x]
  simp
theorem actualAffineTranslate432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)(t x:LiftVector)(i:Fin 4):
    firstLiftedAffine432 b c (t+x) i=firstLiftedAffine432 b c t i+firstLiftedAffine432 b c x i:=by
  unfold firstLiftedAffine432
  simp [Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,mul_add]

theorem actualAffineCenteredTranslatedPairMean432(b:Fin 4→Fin 4→ℝ)
    (hskew:∀i j,b i j= -b j i)(c:ℝ)(lift:I→LiftVector)(t:LiftVector)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)(x:I):
    (∑u:I,∑j:Fin 4,((lift u-lift x) j:ℝ)*
      firstLiftedAffine432 b c (t+lift x) j)=
    -(Fintype.card I:ℝ)*(∑j:Fin 4,(lift x j:ℝ)*firstLiftedAffine432 b c t j):=by
  simp_rw [actualAffineTranslate432,mul_add,Finset.sum_add_distrib,
    actualAffineCenteredPairMeanZero432 b hskew c lift hMean x,add_zero]
  rw [Finset.sum_comm]
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,←Finset.sum_mul,
    hMean,zero_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_sub]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualAffinePhysicalTranslatedFrameResponse432(a:Cochain n)(b:Fin 4→Fin 4→ℝ)
    (hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)(c:ℝ)
    (root:Site n)(lift:I→LiftVector)(σ:FrameOrder)(t:LiftVector)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)
    (hSite:∀x,(actualOrderedFrameTable root lift σ).site x=
      rawTopNativePeriodizeLiftSite432 (n:=n) (t+lift x))
    (hRead:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432 (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (x:I):
    frameResponse (actualOrderedFrameTable root lift σ).site (actualOrderedFrameTable root lift σ).pair
      (actualOrderedFrameTable root lift σ).weight a x=
      ∑j:Fin 4,(lift x j:ℝ)*firstLiftedAffine432 b c t j:=by
  unfold frameResponse
  rw [hSite x]
  simp only [actualOrderedFrameTable]
  have hW(u:I)(o:FrameOrder):
      sumSigned a (rawTopNativePeriodizeLiftSite432 (n:=n) (t+lift x)) (actualOrderedLiftRoute o (lift u-lift x))=
      actualLiftedAffineWord432 b c (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)):=
      actualLiftedAffinePhysicalWord432 a b c _ _ (hRead x u o)
  simp_rw [hW]
  have hm(u:I): (1/24:ℝ)*(∑o:FrameOrder,
      actualLiftedAffineWord432 b c (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (t+lift x) j:=by
    have he:=actualOrderedFrameAffineMean432 b hdiag hskew c (t+lift x) (lift u-lift x)
    norm_num [Fintype.card_perm,FrameOrder] at he
    simpa only [div_eq_mul_inv,one_mul,mul_comm,Pi.sub_apply,Int.cast_sub] using he
  have hm'(u:I):(∑o:FrameOrder,(1/24:ℝ)*
      actualLiftedAffineWord432 b c (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (t+lift x) j:=by
    rw [←Finset.mul_sum,hm]
  simp_rw [hm']
  rw [actualAffineCenteredTranslatedPairMean432 b hskew c lift t hMean x]
  have hc:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [hc] <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffinePhysicalTranslatedFrameResponse432
#print axioms Step17Source.Occupied.Marked.actualAffinePhysicalFrameResponseZero432

/-! Step05ActualNativeAffineProtectedRecord432 exact physical affine source -/

/-! Actual original protected record: same ordered draw roster, both
physical endpoint frames in ONE lifted affine chart, same actual straight
connector. Relative right-frame correction is retained until averaging. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualAffineProtectedRecordLinear432(hL:0<L)(hodd:L%2=1)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(a:Cochain N.val)
    (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)
    (c:ℝ)(t:LiftVector)
    (hMean:∀j,∑u:I,(D.lift u j:ℝ)=0)
    (hRoot:D.rootL=rawTopNativePeriodizeLiftSite432 (n:=N.val) t)
    (hReadL:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432 (t+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (hReadR:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432
      ((t+(fun j=>if D.axis=j then (L:ℤ) else 0))+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (hReadS:∀q:ActualFirstVariableOffsetChoice L J,∀d∈rawTopNativeLiftedPathDescriptors432
      (t+D.lift (D.member q)) (List.replicate L (.inl D.axis)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1=firstLiftedAffine432 b c d.1.1 d.1.2):
    actualFirstRecordRootedBondLinear432 D a=(L:ℝ)*firstLiftedAffine432 b c t D.axis:=by
  let tR:LiftVector:=t+(fun j=>if D.axis=j then (L:ℤ) else 0)
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  have hAxis:axisRoute D.axis (L:ℤ)=List.replicate L (.inl D.axis):=by simp [axisRoute]
  have hRootR:D.rootR=rawTopNativePeriodizeLiftSite432 (n:=N.val) tR:=by
    rw [←D.rootSpacing,hRoot,←hAxis,actualAffinePeriodizedEndSigned432]
    congr 1
    funext j
    simp [tR,axisRoute_net,Pi.add_apply]
  have hSiteL(x:I):WL.site x=rawTopNativePeriodizeLiftSite432 (n:=N.val) (t+D.lift x):=by
    simp only [WL,actualOrderedFrameTable,hRoot,actualAffinePeriodizedCanonicalEnd432]
  have hSiteR(x:I):WR.site x=rawTopNativePeriodizeLiftSite432 (n:=N.val) (tR+D.lift x):=by
    simp only [WR,actualOrderedFrameTable,hRootR,actualAffinePeriodizedCanonicalEnd432]
  have hFL(x:I):frameResponse WL.site WL.pair WL.weight a x=
      ∑j:Fin 4,(D.lift x j:ℝ)*firstLiftedAffine432 b c t j:=
    actualAffinePhysicalTranslatedFrameResponse432 a b hdiag hskew c D.rootL D.lift D.σL t hMean hSiteL hReadL x
  have hFR(x:I):frameResponse WR.site WR.pair WR.weight a x=
      ∑j:Fin 4,(D.lift x j:ℝ)*firstLiftedAffine432 b c tR j:=
    actualAffinePhysicalTranslatedFrameResponse432 a b hdiag hskew c D.rootR D.lift D.σR tR hMean hSiteR hReadR x
  have hS(q:ActualFirstVariableOffsetChoice L J):
      sumSigned a (WL.site (D.member q)) (List.replicate L (.inl D.axis))=
      (L:ℝ)*firstLiftedAffine432 b c (t+D.lift (D.member q)) D.axis:=by
    rw [hSiteL,actualLiftedAffinePhysicalWord432 a b c _ _ (hReadS q),←hAxis,
      actualLiftedAffineAxisRoute432 b hdiag]
    norm_cast
  have hDraw(j:Fin 4):(∑q:ActualFirstVariableOffsetChoice L J,(D.lift (D.member q) j:ℝ))=0:=by
    simp_rw [D.memberLift]
    exact_mod_cast actualFirstDrawOffsetSumZero432 L J hodd j
  change (∑q:ActualFirstVariableOffsetChoice L J,(1/(L:ℝ)^(4*J))*
    ((frameResponse WL.site WL.pair WL.weight a (D.member q)-frameResponse WL.site WL.pair WL.weight a D.r0)+
       sumSigned a (WL.site (D.member q)) (List.replicate L (.inl D.axis))-
       (frameResponse WR.site WR.pair WR.weight a (D.member q)-frameResponse WR.site WR.pair WR.weight a D.r0)))=_
  let W:ℝ:=1/(L:ℝ)^(4*J)
  let F:=fun (v:LiftVector) (q:ActualFirstVariableOffsetChoice L J)=>
    ∑j:Fin 4,(D.lift (D.member q) j:ℝ)*firstLiftedAffine432 b c v j
  let S:=fun q:ActualFirstVariableOffsetChoice L J=>firstLiftedAffine432 b c (D.lift (D.member q)) D.axis
  let C:ℝ:=(L:ℝ)*firstLiftedAffine432 b c t D.axis
  have he(q:ActualFirstVariableOffsetChoice L J):
    (frameResponse WL.site WL.pair WL.weight a (D.member q)-frameResponse WL.site WL.pair WL.weight a D.r0)+
       sumSigned a (WL.site (D.member q)) (List.replicate L (.inl D.axis))-
       (frameResponse WR.site WR.pair WR.weight a (D.member q)-frameResponse WR.site WR.pair WR.weight a D.r0)=
       C+(L:ℝ)*S q+F t q-F tR q:=by
    rw [hFL,hFL,hFR,hFR,hS,D.rootLift]
    simp only [Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,sub_zero,
      actualAffineTranslate432,C,S,F]
    ring
  simp_rw [he]
  change (∑q:ActualFirstVariableOffsetChoice L J,W*(C+(L:ℝ)*S q+F t q-F tR q))=C
  have hF(v:LiftVector):(∑q:ActualFirstVariableOffsetChoice L J,F v q)=0:=by
    unfold F
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,hDraw,zero_mul]
    simp
  have hS0:(∑q:ActualFirstVariableOffsetChoice L J,S q)=0:=by
    unfold S firstLiftedAffine432
    rw [←Finset.mul_sum,Finset.sum_comm]
    simp_rw [←Finset.sum_mul,hDraw,zero_mul]
    simp
  have hWF(v:LiftVector):(∑q:ActualFirstVariableOffsetChoice L J,W*F v q)=0:=by
    rw [←Finset.mul_sum,hF,mul_zero]
  have hWS:(∑q:ActualFirstVariableOffsetChoice L J,W*((L:ℝ)*S q))=0:=by
    rw [←Finset.mul_sum,←Finset.mul_sum,hS0,mul_zero,mul_zero]
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hWF t,hWF tR,hWS,add_zero,add_zero,sub_zero,←Finset.sum_mul]
  exact congrArg (fun z:ℝ=>z*C) (actualFirstRecordOffsetWeight432 (J:=J) hL) |>.trans (one_mul C)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffineProtectedRecordLinear432

/-! Step05ActualNativeAffineRectMean432 exact physical affine source -/

/-! The literal centered rectangle integer-offset roster, not a fitted
sample estimate. Reflection of each coordinate preserves the original
full enumeration and negates its lift. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
def actualAffinePatchReflect432(P:ℕ):(Fin 4→Fin (2*P+1))≃(Fin 4→Fin (2*P+1)) where
  toFun q:=fun j=>(q j).rev
  invFun q:=fun j=>(q j).rev
  left_inv q:=by funext j; simp
  right_inv q:=by funext j; simp

theorem actualAffinePatchReflectOffset432(P:ℕ)(q:Fin 4→Fin (2*P+1))(j:Fin 4):
    (((actualAffinePatchReflect432 P q j).val:ℤ)-(P:ℤ))=-(((q j).val:ℤ)-(P:ℤ)):=by
  change (((q j).rev.val:ℤ)-(P:ℤ))=_
  rw [Fin.val_rev]
  have h:=(q j).isLt
  omega

theorem actualAffinePatchOffsetMean432(P:ℕ)(j:Fin 4):
    (∑q:Fin 4→Fin (2*P+1),(((q j).val:ℤ)-(P:ℤ)))=0:=by
  have h:=Equiv.sum_comp (actualAffinePatchReflect432 P)
    (fun q:Fin 4→Fin (2*P+1)=>((q j).val:ℤ)-(P:ℤ))
  simp_rw [actualAffinePatchReflectOffset432] at h
  rw [Finset.sum_neg_distrib] at h
  omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffinePatchOffsetMean432

/-! Step05ActualNativeAffineRecordRectMean432 exact physical affine source -/

/-! Actual protected record's finite uniform member roster, when it is
the original centered rectangle registration. Exact enumerated
reindexing, not an independent fitted mean or a sample approximation. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualAffineProtectedRectMean432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (P:ℕ)(e:I≃(Fin 4→Fin (2*P+1)))
    (hLift:∀q j,D.lift q j=((e q j).val:ℤ)-(P:ℤ))(j:Fin 4):
    (∑q:I,(D.lift q j:ℝ))=0:=by
  have h:(∑q:I,D.lift q j)=0:=by
    simp_rw [hLift]
    exact (Equiv.sum_comp e (fun z:Fin 4→Fin (2*P+1)=>((z j).val:ℤ)-(P:ℤ))).trans
      (actualAffinePatchOffsetMean432 P j)
  exact_mod_cast h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffineProtectedRectMean432
