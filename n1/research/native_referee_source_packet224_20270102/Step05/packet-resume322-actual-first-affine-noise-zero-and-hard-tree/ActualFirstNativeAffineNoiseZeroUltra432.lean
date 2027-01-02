import ActualFirstNativeAffineSoftDirectUltra432
import ActualFirstPermittedRootGridUltra432

/-! Literal original signed coarse B and protected Q1 of SAME raw
hard local affine field. Actual native fineCenter is the periodized
L-lift of the true coarse coordinate. Local reference noise residual
is exactly zero, simultaneously every true signed channel/color. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeFineCenterAffineLift432(y:LiftVector):
    fineCenter L hL hNM (rawTopNativePeriodizeLiftSite432 (n:=M.val) y)=
      rawTopNativePeriodizeLiftSite432 (n:=N.val) (fun j=>(L:ℤ)*y j):=by
  have hEq:actualA0OriginalNativeSiteCoord432 (fineCenter L hL hNM (rawTopNativePeriodizeLiftSite432 (n:=M.val) y))=
      actualA0OriginalNativeSiteCoord432 (rawTopNativePeriodizeLiftSite432 (n:=N.val) (fun j=>(L:ℤ)*y j)):=by
    funext j
    rw [show rawTopNativePeriodizeLiftSite432 (n:=N.val) (fun j=>(L:ℤ)*y j)=actualA0OriginalNativeSiteOfCoord432 (fun j=>(((L:ℤ)*y j:ℤ):ZMod N.val)) from rfl,actualA0OriginalNativeCoordSite432]
    unfold actualA0OriginalNativeSiteCoord432
    rw [finEquiv_cast,fineCenterCoord]
    let q:=coord (actualA0OriginalNativeSiteOfCoord432 (n:=M.val) (fun k=>(y k:ZMod M.val))) j
    have hq:(q.val:ZMod M.val)=(y j:ZMod M.val):=by
      rw [←finEquiv_cast]
      exact congrFun (actualA0OriginalNativeCoordSite432 (fun k=>(y k:ZMod M.val))) j
    change ((L*q.val:ℕ):ZMod N.val)=((L:ℤ)*y j:ℤ)
    calc
      _=actualFirstScaleMIDLift432 N M L (q.val:ZMod M.val):=by
        unfold actualFirstScaleMIDLift432
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt q.isLt]
        push_cast
        rfl
      _=_:=by rw [hq,actualFirstScaleMIDLift_int432 N M L hNM]
  simpa only [actualA0OriginalNativeSiteCoordInv432] using congrArg actualA0OriginalNativeSiteOfCoord432 hEq

def actualFirstNativeCoarseAffineField432(P:ℕ)(b:Fin 3→Fin 4→Fin 4→ℝ):ActualFirstNativePotential432 M.val:=
  fun e=>actualFirstNativeLocalAffine432 P (rawTopNativePeriodizeLiftSite432 (n:=M.val) 0) (b e.2) 1 e.1

theorem actualFirstNativeCoarseSignedAffineRead432(P Y:ℕ)(hP:2*P<M.val)(hBox:Y+1≤P)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)
    (h:ActualFirstSignedChannel432)(y:LiftVector)(hy:∀j,|y j|≤(Y:ℤ))(i:Fin 4)(col:Fin 3):
    actualFirstNativeSignedCoarsePotential432 M h (actualFirstNativeCoarseAffineField432 M P b)
      ((rawTopNativePeriodizeLiftSite432 (n:=M.val) y,i),col)=firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) 1 y i:=by
  unfold actualFirstNativeSignedCoarsePotential432
  dsimp only
  rw [actualFirstAffineSignedNativeStored432]
  let z:=actualFirstAffineSignedStoredLift432 h y i
  have hz(j:Fin 4):|z j|≤(P:ℤ):=(actualFirstAffineSignedBounds432 h y i Y hy j).trans (by exact_mod_cast hBox)
  have hr:actualFirstNativeCoarseAffineField432 M P b ((rawTopNativePeriodizeLiftSite432 z,h.1 i),col)=
      firstLiftedAffine432 (b col) 1 z (h.1 i):=by
    unfold actualFirstNativeCoarseAffineField432
    rw [←actualFirstAffinePeriodizeEnd432 z]
    exact actualFirstNativeLocalAffineRead432 P hP _ _ _ z hz _
  rw [hr]
  exact actualFirstAffineSignedStoredValue432 h (b col) (hdiag col) 1 y i

theorem actualFirstNativeSoftAffineScale432(hL:0<L)(b:Fin 4→Fin 4→ℝ)(y:LiftVector)(i:Fin 4):
    (L:ℝ)*firstLiftedAffine432 b (1/(L:ℝ)^2) (fun j=>(L:ℤ)*y j) i=
      firstLiftedAffine432 b 1 y i:=by
  have h:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  unfold firstLiftedAffine432
  push_cast
  have he:(∑j:Fin 4,((L:ℝ)*(y j:ℝ))*b j i)=
      (L:ℝ)*(∑j:Fin 4,(y j:ℝ)*b j i):=by simp [Finset.mul_sum,mul_assoc]
  rw [he]
  field_simp [h] <;> ring

theorem actualFirstNativeAffineNoiseZero432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hodd:L%2=1)(Ppatch Pmid Praw Pcoarse Y:ℕ)
    (hPraw:2*Praw<(N*2).val)(hPcoarse:2*Pcoarse<M.val)
    (hBox:2*Pmid+3≤Praw)(hCbox:Y+1≤Pcoarse)(hLocal:L*Y+L+9*Ppatch≤Pmid)
    (hPatch:∀h x j,|(S h).lift x j|≤(Ppatch:ℤ))
    (hMean:∀h j,∑x:I,((S h).lift x j:ℝ)=0)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (κ:ℝ)(h:ActualFirstSignedChannel432)(y:LiftVector)(hy:∀j,|y j|≤(Y:ℤ))(i:Fin 4)(col:Fin 3):
    actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
      (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
      (actualFirstNativeCoarseAffineField432 M Pcoarse b)
      (.inr (h,(rawTopNativePeriodizeLiftSite432 (n:=M.val) y,i),col))=0:=by
  let e:Link M.val:=(rawTopNativePeriodizeLiftSite432 (n:=M.val) y,i)
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
  let t:LiftVector:=fun j=>(L:ℤ)*y j
  have ht(j:Fin 4):|t j|≤((L*Y:ℕ):ℤ):=by
    change |(L:ℤ)*y j|≤_
    rw [abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤L),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hy j) (by positivity)
  have hRoot:D.rootL=rawTopNativePeriodizeLiftSite432 (n:=N.val) t:=
    actualFirstNativeFineCenterAffineLift432 N M L hL hNM y
  have hQ:=actualFirstNativeAffineSoftPhysicalQ1Read432 N cutF cutN hL hodd D Pmid Praw Ppatch (L*Y)
    hPraw hBox hLocal (hPatch h) t ht hRoot (hMean h) b hdiag hskew h col
  have hB:=actualFirstNativeCoarseSignedAffineRead432 M Pcoarse Y hPcoarse hCbox b hdiag h y hy i col
  have hScale:=actualFirstNativeSoftAffineScale432 L hL (actualFirstAffineSignedTensor432 h (b col)) y i
  change actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h
    (actualFirstNativeRawAffineField432 N cutF cutN L Praw b) e col=_ at hQ
  change (1/Real.sqrt 384*Real.sqrt κ)*(actualFirstNativeSignedCoarsePotential432 M h
    (actualFirstNativeCoarseAffineField432 M Pcoarse b) (e,col)-actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h
    (actualFirstNativeRawAffineField432 N cutF cutN L Praw b) e col)=0
  rw [hQ,hB]
  change _*((firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) 1 y i)-
    (L:ℝ)*firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) (1/(L:ℝ)^2) t i)=0
  change _*(firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) 1 y i - (L:ℝ)*firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) (1/(L:ℝ)^2) (fun j=>(L:ℤ)*y j) i)=0
  rw [hScale,sub_self,mul_zero]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeFineCenterAffineLift432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAffineNoiseZero432
