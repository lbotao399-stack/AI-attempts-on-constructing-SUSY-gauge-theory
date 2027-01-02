import ActualFirstNativeHardPhysicalUltraBase432
import OriginalActualNativeCanonicalLiftPath851
import ActualFirstLocalCanonicalGradient432
import ActualProtectedRecordGeometryCore432
import ActualOldPhysicalReadClosureCore432
import ActualFirstRootedBondLinearBound432
import OriginalActualNativeGroupedPathPrice851
import ActualFirstOrderedRouteLength432
import ActualFirstNativeRootedBondLinearMap432
/-! Anchor-backed actual physical source coimport: only internal imports removed, narrow exact literal coordinate and reverse-route splits. -/

/-! Exact retained source body ActualFirstNativeLiftNoAliasThin432 from first-hard-native-ultra -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]
def actualA0OriginalNativeSiteOfCoord432(x:Fin 4→ZMod n):Site n:=
  ((ZMod.finEquiv n).symm (x 0),(ZMod.finEquiv n).symm (x 1),
    (ZMod.finEquiv n).symm (x 2),(ZMod.finEquiv n).symm (x 3))
def actualA0OriginalNativeSiteCoord432(x:Site n):Fin 4→ZMod n:=
  fun k=>ZMod.finEquiv n (coord x k)

theorem actualA0OriginalNativeCoordSite432(x:Fin 4→ZMod n):
    actualA0OriginalNativeSiteCoord432 (actualA0OriginalNativeSiteOfCoord432 x)=x:=by
  funext k
  fin_cases k <;> simp [actualA0OriginalNativeSiteCoord432,actualA0OriginalNativeSiteOfCoord432,coord]

theorem actualA0OriginalNativeSiteCoordInv432(x:Site n):
    actualA0OriginalNativeSiteOfCoord432 (actualA0OriginalNativeSiteCoord432 x)=x:=by
  rcases x with ⟨x0,x1,x2,x3⟩
  simp [actualA0OriginalNativeSiteCoord432,actualA0OriginalNativeSiteOfCoord432,coord]

theorem actualA0OriginalNativeStepCoord432(x:Site n)(s:Step)(k:Fin 4):
    actualA0OriginalNativeSiteCoord432 (stepEnd x s) k=
      actualA0OriginalNativeSiteCoord432 x k+(signedNet [s] k:ZMod n):=by
  rcases s with j|j <;> fin_cases j <;> fin_cases k <;>
    simp [actualA0OriginalNativeSiteCoord432,stepEnd,advance,retreat,coord,signedNet,List.count_cons,beq_iff_eq,map_add,map_sub,sub_eq_add_neg]

theorem actualA0OriginalNativeSignedEndCoord432(x:Site n)(p:List Step)(k:Fin 4):
    actualA0OriginalNativeSiteCoord432 (endSigned x p) k=
      actualA0OriginalNativeSiteCoord432 x k+(signedNet p k:ZMod n):=by
  induction p generalizing x with
  | nil=>simp [endSigned,signedNet]
  | cons s p ih=>
    change actualA0OriginalNativeSiteCoord432 (endSigned (stepEnd x s) p) k=_
    rw [ih,actualA0OriginalNativeStepCoord432]
    have he:signedNet (s::p) k=signedNet [s] k+signedNet p k:=
      signedNet_append [s] p k
    rw [he,Int.cast_add,add_assoc]

def rawTopNativePeriodizeLiftSite432(z:LiftVector):Site n:=
  actualA0OriginalNativeSiteOfCoord432 (fun k=>(z k:ZMod n))

theorem rawTopNativeLiftSiteNoAlias432(P:ℕ)(hP:2*P<n)(x z:LiftVector)
    (hx:∀j,|x j|≤(P:ℤ))(hz:∀j,|z j|≤(P:ℤ))
    (h:rawTopNativePeriodizeLiftSite432 (n:=n) x=rawTopNativePeriodizeLiftSite432 (n:=n) z):x=z:=by
  funext j
  have he:=congrArg (fun y=>actualA0OriginalNativeSiteCoord432 y j) h
  simp only [rawTopNativePeriodizeLiftSite432,actualA0OriginalNativeCoordSite432] at he
  obtain ⟨d,hd⟩:((n:ℤ)∣z j-x j):=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hAbs:|z j-x j|<(n:ℤ):=by
    have h1:=abs_le.mp (hx j)
    have h2:=abs_le.mp (hz j)
    have hP':2*(P:ℤ)<(n:ℤ):=by exact_mod_cast hP
    rw [abs_lt]
    constructor <;> linarith
  rw [hd,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤n)] at hAbs
  have hn:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd':|d|<1:=by
    by_contra! hh
    have hle:=mul_le_mul_of_nonneg_left hh hn.le
    linarith
  have hd0:d=0:=by rw [abs_lt] at hd';omega
  rw [hd0,mul_zero] at hd
  linarith


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftSiteNoAlias432

/-! Exact retained source body ActualOldFrameFlatReverseSum432 from first-hard-native-ultra -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativePathEdit948
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFrameFlatReverseSum432 (A:Cochain n)(x:Site n)(p:List Step):
    sumSigned A (endSigned x p) (reverseGaugeRoute p)= -sumSigned A x p:=by
  induction p generalizing x with
  | nil=>simp [reverseGaugeRoute,sumSigned,endSigned]
  | cons s p ih=>
    simp only [reverseGaugeRoute,endSigned,sumSigned,sumSigned_append,ih]
    rw [actualGaugeReverseEnd]
    rcases s with j|j
    all_goals simp [stepVal,stepEnd,reverseStep,retreat_advance,advance_retreat] <;> ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameFlatReverseSum432

/-! Exact retained source body ActualFirstBoundedPhysicalSameLift432 from first-hard-tree-native -/

/-! Equal true native endpoint forces equal signed cover lift only
when both actual route lengths fit within strictly less than half
the physical period. This is the finite large-period nonalias receipt
for the actual compound tree root path vs its true 2L coarse connector. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualFirstSignedNetLength432(p:List Step)(i:Fin 4):
    |signedNet p i|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:((p.count (.inl i)):ℤ)≤(p.length:ℤ):=by exact_mod_cast List.count_le_length (a:=(Sum.inl i:Step)) (l:=p)
  have hn:((p.count (.inr i)):ℤ)≤(p.length:ℤ):=by exact_mod_cast List.count_le_length (a:=(Sum.inr i:Step)) (l:=p)
  rw [abs_le]
  constructor <;> omega

theorem actualFirstBoundedEndpointSameLift432(P:ℕ)(hP:2*P<n)(x:Site n)(p q:List Step)
    (hp:p.length≤P)(hq:q.length≤P)(he:endSigned x p=endSigned x q):
    SameLift p q:=by
  have hc(k:Fin 4):(signedNet p k:ZMod n)=(signedNet q k:ZMod n):=by
    have h:=congrArg (fun y=>actualA0OriginalNativeSiteCoord432 y k) he
    rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeSignedEndCoord432] at h
    exact add_left_cancel h
  have hsite:rawTopNativePeriodizeLiftSite432 (n:=n) (signedNet p)=
      rawTopNativePeriodizeLiftSite432 (n:=n) (signedNet q):=by
    unfold rawTopNativePeriodizeLiftSite432
    congr 1
    funext k;exact hc k
  have hv:=rawTopNativeLiftSiteNoAlias432 P hP (signedNet p) (signedNet q)
    (fun k=>(actualFirstSignedNetLength432 p k).trans (by exact_mod_cast hp))
    (fun k=>(actualFirstSignedNetLength432 q k).trans (by exact_mod_cast hq)) hsite
  intro k
  have hh:=congrFun hv k
  unfold signedNet at hh
  omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstBoundedEndpointSameLift432

/-! Exact retained source body ActualFirstNativeLocalCoverGradient432 from first-hard-tree-native -/

/-! Explicit true local axial potential on a finite COVER rectangle
of the physical native raw hard grid. Outside it arbitrary zero
extension is used only to apply exact gauge gradient covariance.
Strict physical noalias 2R<n makes the local potential unambiguous;
this is not a global torus gradient projection. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

def ActualFirstNativeCoverAt432(P:ℕ)(root x:Site n)(d:LiftVector):Prop:=
    (∀i,|d i|≤(P:ℤ)) ∧ endSigned root (canonicalRoute d)=x

theorem actualFirstNativeCoverUnique432(P:ℕ)(hP:2*P<n)(root x:Site n)(d e:LiftVector)
    (hd:ActualFirstNativeCoverAt432 P root x d)(he:ActualFirstNativeCoverAt432 P root x e):d=e:=by
  have hh:endSigned root (canonicalRoute d)=endSigned root (canonicalRoute e):=
    hd.2.trans he.2.symm
  have hc(i:Fin 4):(d i:ZMod n)=(e i:ZMod n):=by
    have hz:=congrArg (fun y=>actualA0OriginalNativeSiteCoord432 y i) hh
    rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeSignedEndCoord432,
      canonicalRoute_net,canonicalRoute_net] at hz
    exact add_left_cancel hz
  apply rawTopNativeLiftSiteNoAlias432 P hP d e hd.1 he.1
  unfold rawTopNativePeriodizeLiftSite432
  congr 1
  funext i
  exact hc i

def actualFirstNativeCoverPotential432(P:ℕ)(A:Cochain n)(root:Site n)(x:Site n):ℝ:=by
  classical
  exact if h:∃d,ActualFirstNativeCoverAt432 P root x d then
    actualLocalAxialPotential432 A root (Classical.choose h) else 0

theorem actualFirstNativeCoverPotentialRead432(P:ℕ)(hP:2*P<n)(A:Cochain n)
    (root x:Site n)(d:LiftVector)(hd:ActualFirstNativeCoverAt432 P root x d):
    actualFirstNativeCoverPotential432 P A root x=actualLocalAxialPotential432 A root d:=by
  classical
  unfold actualFirstNativeCoverPotential432
  rw [dif_pos ⟨d,hd⟩]
  congr 1
  exact actualFirstNativeCoverUnique432 P hP root x _ d (Classical.choose_spec ⟨d,hd⟩) hd

theorem actualFirstNativeCanonicalLengthBound432(P:ℕ)(d:LiftVector)(h:∀i,|d i|≤(P:ℤ)):
    (canonicalRoute d).length≤4*P:=by
  rw [canonicalRoute_length]
  calc
    _≤∑i:Fin 4,P:=by
      apply Finset.sum_le_sum
      intro i _
      have hi:=h i
      rw [←Int.natCast_natAbs] at hi
      exact_mod_cast hi
    _=_:=by simp

theorem actualFirstNativeCoverGradientReadBound432(P:ℕ)(hP:2*P<n)(A:Cochain n)
    (root x:Site n)(i:Fin 4)(d:LiftVector)
    (hd:ActualFirstNativeCoverAt432 P root x d)
    (he:∀j,|d j+actualSignedStepLift432 (.inl i) j|≤(P:ℤ))
    (C:ℝ)(hC:0≤C)
    (hCap:ActualLocalPrefixSquareCap432 A root (12*P+1) C):
    |(A-gradient (actualFirstNativeCoverPotential432 P A root)) (x,i)|≤
      ((12*P+1:ℕ):ℝ)^2*C:=by
  let e:LiftVector:=fun j=>d j+actualSignedStepLift432 (.inl i) j
  have he':ActualFirstNativeCoverAt432 P root (advance x i) e:=by
    refine ⟨he,?_⟩
    have hLift:=actualCanonicalAppendStepSameLift432 d (.inl i)
    have hEnd:=Step17Source.Occupied.HardTwo.actualSameLiftEnd root _ _ hLift
    rw [endSigned_append,hd.2] at hEnd
    exact hEnd.symm
  have hl1:=actualFirstNativeCanonicalLengthBound432 P d hd.1
  have hl2:=actualFirstNativeCanonicalLengthBound432 P e he
  have hl:((canonicalRoute d++[Sum.inl i]).length+2*(canonicalRoute e).length)≤12*P+1:=by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hc:ActualLocalPrefixSquareCap432 A root
      ((canonicalRoute d++[Sum.inl i]).length+2*(canonicalRoute e).length) C:=by
    intro p hp s t
    exact hCap p (hp.trans hl) s t
  have h:=actualLocalAxialGradientDefect432 A root d (.inl i) C hC hc
  rw [hd.2] at h
  change |A (x,i)-(actualLocalAxialPotential432 A root e-actualLocalAxialPotential432 A root d)|≤_ at h
  change |A (x,i)-(actualFirstNativeCoverPotential432 P A root (advance x i)-
    actualFirstNativeCoverPotential432 P A root x)|≤_
  rw [actualFirstNativeCoverPotentialRead432 P hP A root _ _ he',
    actualFirstNativeCoverPotentialRead432 P hP A root _ _ hd]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left hl 2) hC)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeCoverGradientReadBound432

/-! Exact retained source body ActualFirstNativeForestEdgePath432 from first-hard-tree-native -/

/-! Literal native original chosen hard-fine forest path through one
positive stored edge. Retain the two true chosen root routes and actual
negative predecessor on the reverse read. No arbitrary canonical tree.
The active cochain zero on all original forest stored occurrences
implies exact signed tree path integral = that physical fine entry. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualFirstNativeTreeEdgePath432 (F:ActualAuxiliaryForestPaths n)(e:Link n):List Step:=
  (F.route e.1 ++ [.inl e.2]) ++ reverseGaugeRoute (F.route (advance e.1 e.2))

theorem actualFirstNativeForestRouteReadZero432(F:ActualAuxiliaryForestPaths n)
    (A:Cochain n)(x:Site n)(hTree:∀e∈actualRouteReads (F.root x) (F.route x),A e=0):
    sumSigned A (F.root x) (F.route x)=0:=by
  have h:=actualSumSigned_readBound432 A (F.root x) (F.route x) 0 (le_refl _)
    (fun e he=>by simp [hTree e he])
  rw [mul_zero,abs_nonpos_iff] at h
  exact h

theorem actualFirstNativeTreeEdgePathRead432(F:ActualAuxiliaryForestPaths n)
    (A:Cochain n)(hTree:∀x:Site n,∀e∈actualRouteReads (F.root x) (F.route x),A e=0)
    (e:Link n):
    sumSigned A (F.root e.1) (actualFirstNativeTreeEdgePath432 F e)=A e:=by
  unfold actualFirstNativeTreeEdgePath432
  rw [sumSigned_append,endSigned_append,F.endpoint,sumSigned_append,F.endpoint]
  have h1:=actualFirstNativeForestRouteReadZero432 F A e.1 (hTree e.1)
  have h2:=actualFirstNativeForestRouteReadZero432 F A (advance e.1 e.2) (hTree (advance e.1 e.2))
  rw [h1]
  simp only [sumSigned,stepVal,stepEnd,endSigned,add_zero,zero_add]
  have hr:=actualFrameFlatReverseSum432 A (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))
  rw [F.endpoint] at hr
  rw [hr,h2,neg_zero,add_zero]

theorem actualFirstNativeTreeEdgePathEnd432(F:ActualAuxiliaryForestPaths n)(e:Link n):
    endSigned (F.root e.1) (actualFirstNativeTreeEdgePath432 F e)=F.root (advance e.1 e.2):=by
  unfold actualFirstNativeTreeEdgePath432
  rw [endSigned_append,endSigned_append,F.endpoint]
  simp only [endSigned,stepEnd]
  have hr:=actualGaugeReverseEnd (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))
  rw [F.endpoint] at hr
  exact hr

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeTreeEdgePathRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeTreeEdgePathEnd432

/-! Exact retained source body ActualFirstNativeCoverReach432 from first-hard-tree-native -/

/-! Actual true ordered path reach and finite rooted prefix hull, no
nearest wrapped substitute. Every stored negative predecessor is
itself the actual end of one more signed step. Finite path-ball
cardinality is bounded by the original integer rectangle only; aliases
can coalesce sites, never multiply the upper count. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualFirstNativePathStoredBaseReach432(root:Site n)(p:List Step)(e:Link n)
    (he:e∈actualRouteReads root p):
    ∃q:List Step,q.length≤p.length ∧ endSigned root q=e.1:=by
  induction p generalizing root with
  | nil=>simp [actualRouteReads] at he
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · subst e
      cases s with
      | inl i=>exact ⟨[],by simp,rfl⟩
      | inr i=>exact ⟨[.inr i],by simp,rfl⟩
    · obtain ⟨q,hq,hend⟩:=ih (stepEnd root s) he
      exact ⟨s::q,by simpa only [List.length_cons] using Nat.add_le_add_right hq 1,hend⟩

theorem actualFirstNativePathSquareCap432(A:Cochain n)(root:Site n)(R:ℕ)(C:ℝ)
    (h:∀p:List Step,p.length≤R+2→∀i j,|curl A (endSigned root p) i j|≤C):
    ActualLocalPrefixSquareCap432 A root R C:=by
  intro p hp s t
  rw [actualLinearSignedSquare_absCurl432]
  cases s with
  | inl i=>
    cases t with
    | inl j=>exact h p (by omega) i j
    | inr j=>
      have ht:=h (p++[.inr j]) (by simp;omega) i j
      simpa [endSigned_append,endSigned,stepEnd,actualLinearSquareBase432,actualLinearSquareAxis432] using ht
  | inr i=>
    cases t with
    | inl j=>
      have ht:=h (p++[.inr i]) (by simp;omega) i j
      simpa [endSigned_append,endSigned,stepEnd,actualLinearSquareBase432,actualLinearSquareAxis432] using ht
    | inr j=>
      have ht:=h (p++[.inr i,.inr j]) (by simp;omega) i j
      simpa [endSigned_append,endSigned,stepEnd,actualLinearSquareBase432,actualLinearSquareAxis432] using ht

theorem actualFirstNativeReachSignedLift432(root:Site n)(p:List Step):
    endSigned root (canonicalRoute (signedNet p))=endSigned root p:=by
  apply actualSameLiftEnd
  intro i
  have h:=canonicalRoute_net (signedNet p) i
  change (List.count (.inl i) (canonicalRoute (signedNet p)):ℤ)-
    (List.count (.inr i) (canonicalRoute (signedNet p)):ℤ)=
    (List.count (.inl i) p:ℤ)-(List.count (.inr i) p:ℤ) at h
  omega

theorem actualFirstNativeCoverAtPath432(P:ℕ)(root:Site n)(p:List Step)(hp:p.length≤P):
    ActualFirstNativeCoverAt432 P root (endSigned root p) (signedNet p):=
  ⟨fun i=>(actualFirstSignedNetLength432 p i).trans (by exact_mod_cast hp),
    actualFirstNativeReachSignedLift432 root p⟩

theorem actualFirstNativeLocalCoverReadFromPath432(P:ℕ)(hP:2*P<n)
    (A:Cochain n)(root:Site n)(p:List Step)(hp:p.length+1≤P)
    (e:Link n)(he:e∈actualRouteReads root p)
    (C:ℝ)(hC:0≤C)
    (hCap:ActualLocalPrefixSquareCap432 A root (12*P+1) C):
    |(A-gradient (actualFirstNativeCoverPotential432 P A root)) e|≤
      ((12*P+1:ℕ):ℝ)^2*C:=by
  obtain ⟨q,hq,hx⟩:=actualFirstNativePathStoredBaseReach432 root p e he
  have hd:ActualFirstNativeCoverAt432 P root e.1 (signedNet q):=by
    rw [←hx]
    exact actualFirstNativeCoverAtPath432 P root q (by omega)
  have he':∀j,|signedNet q j+actualSignedStepLift432 (.inl e.2) j|≤(P:ℤ):=by
    intro j
    have h1:=actualFirstSignedNetLength432 q j
    have h2:|actualSignedStepLift432 (.inl e.2) j|≤1:=by
      by_cases hj:j=e.2 <;> simp [actualSignedStepLift432,Pi.single_apply,hj]
    have hh:(q.length:ℤ)+1≤(P:ℤ):=by exact_mod_cast (show q.length+1≤P by omega)
    exact (abs_add_le _ _).trans (by linarith)
  exact actualFirstNativeCoverGradientReadBound432 P hP A root e.1 e.2
    (signedNet q) hd he' C hC hCap

def actualFirstNativePathBall432(root:Site n)(R:ℕ):Finset (Site n):=by
  classical
  exact Finset.univ.image (fun q:Fin 4→Fin (2*R+1)=>
    endSigned root (canonicalRoute (fun i=>((q i).val:ℤ)-(R:ℤ))))

theorem actualFirstNativePathBallCard432(root:Site n)(R:ℕ):
    (actualFirstNativePathBall432 root R).card≤(2*R+1)^4:=by
  unfold actualFirstNativePathBall432
  calc
    _≤(Finset.univ:Finset (Fin 4→Fin (2*R+1))).card:=Finset.card_image_le
    _=_:=by simp [Fintype.card_fun]

theorem actualFirstNativePathBallMem432(root:Site n)(R:ℕ)(p:List Step)(hp:p.length≤R):
    endSigned root p∈actualFirstNativePathBall432 root R:=by
  classical
  let d:=signedNet p
  have hd(i:Fin 4):|d i|≤(R:ℤ):=(actualFirstSignedNetLength432 p i).trans (by exact_mod_cast hp)
  have hpos(i:Fin 4):0≤d i+(R:ℤ):=by have hh:=abs_le.mp (hd i);omega
  let q:Fin 4→Fin (2*R+1):=fun i=>⟨(d i+(R:ℤ)).toNat,by
    have hh:=abs_le.mp (hd i)
    have hc:((d i+(R:ℤ)).toNat:ℤ)=d i+(R:ℤ):=Int.toNat_of_nonneg (hpos i)
    omega⟩
  have he:(fun i:Fin 4=>((q i).val:ℤ)-(R:ℤ))=d:=by
    funext i
    change ((d i+(R:ℤ)).toNat:ℤ)-(R:ℤ)=d i
    rw [Int.toNat_of_nonneg (hpos i)]
    ring
  unfold actualFirstNativePathBall432
  apply Finset.mem_image.mpr
  refine ⟨q,Finset.mem_univ _,?_⟩
  rw [he]
  exact actualFirstNativeReachSignedLift432 root p

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathSquareCap432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeLocalCoverReadFromPath432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathBallCard432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathBallMem432

/-! Exact retained source body ActualFirstNativeProtectedLiftLength432 from first-hard-tree-native -/

/-! The common literal protected patch lift supplies the entire
root and pair route counts before period, including every FrameOrder.
No period-dependent hLen or additional path bound once actual lifted
patch box P has been registered. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable (N:ℕ+){I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualFirstNativeProtectedLiftLength432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(P:ℕ)
    (h:∀x i,|D.lift x i|≤(P:ℤ)):
    (∀x:I,(canonicalRoute (D.lift x)).length≤4*P) ∧
    (∀x u o,(actualOrderedLiftRoute o (D.lift u-D.lift x)).length≤8*P):=
  ⟨fun x=>actualFirstNativeCanonicalLengthBound432 P (D.lift x) (h x),
    fun x u o=>actualFirstOrderedPairLength432 o (D.lift u) (D.lift x) P (h u) (h x)⟩

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeProtectedLiftLength432

/-! Exact retained source body ActualFirstNativePathBallRootHit432 from first-hard-tree-native -/

/-! Before-period incidence cap of actual chosen tree roots. The
local physical square hull is the actual integer cover image; reverse
the real canonical witness and append the actual selected forest path.
Count only native positive stored links and their three colors, with
no global N count and no substitution of nearest wrapped paths. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualFirstNativePathBallWitness432 (x y:Site n)(R:ℕ)
    (hy:y∈actualFirstNativePathBall432 x R):
    ∃p:List Step,p.length≤4*R ∧ endSigned x p=y:=by
  classical
  unfold actualFirstNativePathBall432 at hy
  obtain ⟨q,_,hq⟩:=Finset.mem_image.mp hy
  let d:LiftVector:=fun i=>((q i).val:ℤ)-(R:ℤ)
  have hd:∀i,|d i|≤(R:ℤ):=by
    intro i
    have h:((q i).val:ℤ)<2*(R:ℤ)+1:=by exact_mod_cast (q i).isLt
    have h0:0≤((q i).val:ℤ):=by positivity
    exact abs_le.mpr (by dsimp [d];omega)
  exact ⟨canonicalRoute d,actualFirstNativeCanonicalLengthBound432 R d hd,hq⟩

theorem actualFirstNativeReverseLength432(p:List Step):
    (reverseGaugeRoute p).length=p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [reverseGaugeRoute,ih]

theorem actualFirstNativePathBallTreeHit432(F:ActualAuxiliaryForestPaths n)
    (x y:Site n)(R:ℕ)(hy:y∈actualFirstNativePathBall432 (F.root x) R):
    x∈actualFirstNativePathBall432 y (4*R+F.bound):=by
  obtain ⟨p,hp,he⟩:=actualFirstNativePathBallWitness432 (F.root x) y R hy
  let w:=reverseGaugeRoute p++F.route x
  have hw:w.length≤4*R+F.bound:=by
    dsimp [w]
    rw [List.length_append,actualFirstNativeReverseLength432]
    exact Nat.add_le_add hp (F.length_bound x)
  have hend:endSigned y w=x:=by
    dsimp [w]
    rw [endSigned_append,←he,actualGaugeReverseEnd,F.endpoint]
  rw [←hend]
  exact actualFirstNativePathBallMem432 y _ w hw

/-- Fixing one base square and one color, the raw link marks whose
chosen root hull contains it are contained in an actual finite path
ball at that square times four axes, with no volume factor. -/
theorem actualFirstNativePathBallLinkHitCard432(F:ActualAuxiliaryForestPaths n)
    (y:Site n)(R:ℕ)(c:Fin 3):
    (Finset.univ.filter (fun q:Link n×Fin 3=>
      q.2=c ∧ y∈actualFirstNativePathBall432 (F.root q.1.1) R)).card≤
      4*(2*(4*R+F.bound)+1)^4:=by
  classical
  let S:=actualFirstNativePathBall432 y (4*R+F.bound)
  let T:=((S.product (Finset.univ:Finset (Fin 4))).product {c})
  have hsub:(Finset.univ.filter (fun q:Link n×Fin 3=>
      q.2=c ∧ y∈actualFirstNativePathBall432 (F.root q.1.1) R))⊆T:=by
    intro q hq
    have h:= (Finset.mem_filter.mp hq).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,by simpa using h.1⟩
    exact actualFirstNativePathBallTreeHit432 F q.1.1 y R h.2
  calc
    _≤T.card:=Finset.card_le_card hsub
    _=4*S.card:=by simp [T,Finset.card_product];omega
    _≤_:=Nat.mul_le_mul_left 4 (actualFirstNativePathBallCard432 y (4*R+F.bound))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathBallLinkHitCard432

/-! Exact retained source body ActualFirstNativeHardQ1GradientLocalBound432 from first-hard-tree-native -/

/-! Actual soft rooted predictor on the genuine two stored hard raw
reads. Linear hard transport sends a true native gradient to the
gradient of the potential at the actual odd hard root. Local Q1 error
pays only its own full ordered pair/connector stored read lists, each
raw half exactly once, no cardinal inflation. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstNativeHardMidScalarGradient432(φ:Site (N*2).val→ℝ):
    actualFirstNativeHardMidScalar432 N cutF cutN (gradient φ)=
      gradient (fun x=>φ (actualFirstNativeHardRoot432 N cutF cutN x)):=by
  funext e
  simp only [actualFirstNativeHardMidScalar432,XuGap.ActualNativeAdditiveAxialCurl851.gradient,actualFirstNativeHardRootAdvance432]
  ring

theorem actualFirstNativeHardMidScalarSub432(A B:Cochain (N*2).val):
    actualFirstNativeHardMidScalar432 N cutF cutN (A-B)=
      actualFirstNativeHardMidScalar432 N cutF cutN A-actualFirstNativeHardMidScalar432 N cutF cutN B:=by
  funext e
  simp only [actualFirstNativeHardMidScalar432,Pi.sub_apply]
  ring

theorem actualFirstNativeHardMidScalarReadBound432(A:Cochain (N*2).val)(e:Link N.val)
    (D:ℝ)
    (h0:|A (actualFirstNativeHardRoot432 N cutF cutN e.1,e.2)|≤D)
    (h1:|A (advance (actualFirstNativeHardRoot432 N cutF cutN e.1) e.2,e.2)|≤D):
    |actualFirstNativeHardMidScalar432 N cutF cutN A e|≤2*D:=by
  unfold actualFirstNativeHardMidScalar432
  exact (abs_add_le _ _).trans (by linarith)

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

def actualFirstReferenceNativeHardQ1432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:Cochain (N*2).val):ℝ:=
  actualFirstRecordRootedBondLinear432 D (actualFirstNativeHardMidScalar432 N cutF cutN A)

theorem actualFirstReferenceNativeHardQ1Gradient432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(φ:Site (N*2).val→ℝ):
    actualFirstReferenceNativeHardQ1432 N cutF cutN D (gradient φ)=
      φ (actualFirstNativeHardRoot432 N cutF cutN D.rootR)-
        φ (actualFirstNativeHardRoot432 N cutF cutN D.rootL):=by
  unfold actualFirstReferenceNativeHardQ1432
  rw [actualFirstNativeHardMidScalarGradient432,actualFirstRecordRootedBondGradient432 hL]

theorem actualFirstReferenceNativeHardQ1Sub432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A B:Cochain (N*2).val):
    actualFirstReferenceNativeHardQ1432 N cutF cutN D (A-B)=
      actualFirstReferenceNativeHardQ1432 N cutF cutN D A-
      actualFirstReferenceNativeHardQ1432 N cutF cutN D B:=by
  unfold actualFirstReferenceNativeHardQ1432
  rw [actualFirstNativeHardMidScalarSub432]
  exact map_sub (actualFirstRecordRootedBondLinearMap432 D) _ _

def actualFirstNativeRecordMIDReads432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    Finset (Link N.val):=by
  classical
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  exact (Finset.univ.biUnion fun x:I=>Finset.univ.biUnion fun u:I=>Finset.univ.biUnion fun o:FrameOrder=>
      (actualRouteReads (WL.site x) (WL.pair x u o)).toFinset) ∪
    (Finset.univ.biUnion fun x:I=>Finset.univ.biUnion fun u:I=>Finset.univ.biUnion fun o:FrameOrder=>
      (actualRouteReads (WR.site x) (WR.pair x u o)).toFinset) ∪
    (Finset.univ.biUnion fun d:ActualFirstVariableOffsetChoice L J=>
      (actualRouteReads (WL.site (D.member d)) (List.replicate L (.inl D.axis))).toFinset)

def actualFirstNativeRecordRawHardReads432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    Finset (Link (N*2).val):=by
  classical
  exact (actualFirstNativeRecordMIDReads432 N D).biUnion
    (fun e=>{(actualFirstNativeHardRoot432 N cutF cutN e.1,e.2),
      (advance (actualFirstNativeHardRoot432 N cutF cutN e.1) e.2,e.2)})

theorem actualFirstReferenceNativeHardQ1LocalBound432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:Cochain (N*2).val)
    (Kpair:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hlen:∀x u o,(actualOrderedLiftRoute o (D.lift u-D.lift x)).length≤Kpair)
    (hread:∀e∈actualFirstNativeRecordRawHardReads432 N cutF cutN D,|A e|≤δ):
    |actualFirstReferenceNativeHardQ1432 N cutF cutN D A|≤(4*(Kpair:ℝ)+(L:ℝ))*(2*δ):=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let CL:=actualOrderedFrameRouteCertificate D.rootL D.lift D.σL
  let CR:=actualOrderedFrameRouteCertificate D.rootR D.lift D.σR
  have hm(e:Link N.val)(he:e∈actualFirstNativeRecordMIDReads432 N D):
      |actualFirstNativeHardMidScalar432 N cutF cutN A e|≤2*δ:=by
    apply actualFirstNativeHardMidScalarReadBound432
    · apply hread
      unfold actualFirstNativeRecordRawHardReads432
      exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self _ _⟩
    · apply hread
      unfold actualFirstNativeRecordRawHardReads432
      exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hReadL:∀x u o,∀e∈actualRouteReads (WL.site x) (WL.pair x u o),
      |actualFirstNativeHardMidScalar432 N cutF cutN A e|≤2*δ:=by
    intro x u o e he
    apply hm
    unfold actualFirstNativeRecordMIDReads432
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨u,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,List.mem_toFinset.mpr he⟩⟩⟩
  have hReadR:∀x u o,∀e∈actualRouteReads (WR.site x) (WR.pair x u o),
      |actualFirstNativeHardMidScalar432 N cutF cutN A e|≤2*δ:=by
    intro x u o e he
    apply hm
    unfold actualFirstNativeRecordMIDReads432
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨u,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,List.mem_toFinset.mpr he⟩⟩⟩
  have hReadC:∀d:ActualFirstVariableOffsetChoice L J,
      ∀e∈actualRouteReads (WL.site (D.member d)) (List.replicate L (.inl D.axis)),
      |actualFirstNativeHardMidScalar432 N cutF cutN A e|≤2*δ:=by
    intro d e he
    apply hm
    unfold actualFirstNativeRecordMIDReads432
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr he⟩
  have hh:=actualRootedBondReadBound432 WL.site WR.site WL.pair WR.pair WL.weight WR.weight
    CL.weightNonneg CR.weightNonneg CL.weightNormalized CR.weightNormalized
    D.r0 D.r0 D.member D.member (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) (fun _=>by positivity) (actualFirstRecordOffsetWeight432 (J:=J) hL)
    (actualFirstNativeHardMidScalar432 N cutF cutN A) Kpair Kpair L (2*δ) (by positivity)
    hlen hlen (fun _=>by simp) hReadL hReadR hReadC
  change |actualFirstReferenceNativeHardQ1432 N cutF cutN D A|≤_ at hh
  convert hh using 1 <;> ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstReferenceNativeHardQ1Gradient432
#print axioms Step17Source.Occupied.HardTwo.actualFirstReferenceNativeHardQ1LocalBound432

/-! Exact retained source body ActualFirstNativeHardQ1ReadReach432 from first-hard-tree-native -/

/-! Exact physical rooted path witnesses for every actual raw hard
read of one original protected Q1 record. Include both endpoint
patches, all FrameOrder pairs and every ordered sample connector
on their true roots. Right root reached by actual 2L hard connector.
Finite path length is explicit before period. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualFirstNativeHardRootSpacing432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    endSigned (actualFirstNativeHardRoot432 N cutF cutN D.rootL) (List.replicate (2*L) (.inl D.axis))=
      actualFirstNativeHardRoot432 N cutF cutN D.rootR:=by
  rw [←D.rootSpacing,←actualFirstHardExpandStraight432,actualFirstHardExpandSignedEnd432]

theorem actualFirstNativeHardQ1ReadReach432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (Kroot Kpair:ℕ)(hRootLen:∀x:I,(canonicalRoute (D.lift x)).length≤Kroot)
    (hPairLen:∀x u o,(actualOrderedLiftRoute o (D.lift u-D.lift x)).length≤Kpair)
    (q:Link (N*2).val)(hq:q∈actualFirstNativeRecordRawHardReads432 N cutF cutN D):
    ∃p:List Step,p.length≤2*(Kroot+Kpair+2*L) ∧
      q∈actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN D.rootL) p:=by
  classical
  unfold actualFirstNativeRecordRawHardReads432 at hq
  obtain ⟨e,he,hq⟩:=Finset.mem_biUnion.mp hq
  have hLift(x:Site N.val)(p:List Step)(hp:e∈actualRouteReads x p):
      q∈actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p):=by
    have h:=actualFirstNativeHardExpandedReadMem432 N cutF cutN x p e hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact h.1
    · exact h.2
  unfold actualFirstNativeRecordMIDReads432 at he
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp he with he|he
    · obtain ⟨x,_,he⟩:=Finset.mem_biUnion.mp he
      obtain ⟨u,_,he⟩:=Finset.mem_biUnion.mp he
      obtain ⟨o,_,he⟩:=Finset.mem_biUnion.mp he
      let p:=canonicalRoute (D.lift x)++actualOrderedLiftRoute o (D.lift u-D.lift x)
      have hp:e∈actualRouteReads D.rootL p:=by
        dsimp only [p]
        rw [routeReads_append]
        apply List.mem_append.mpr
        right
        exact List.mem_toFinset.mp he
      refine ⟨actualFirstHardExpandPath432 p,?_,hLift D.rootL p hp⟩
      rw [actualFirstHardExpandLength432]
      dsimp only [p]
      rw [List.length_append]
      have h1:=hRootLen x
      have h2:=hPairLen x u o
      omega
    · obtain ⟨x,_,he⟩:=Finset.mem_biUnion.mp he
      obtain ⟨u,_,he⟩:=Finset.mem_biUnion.mp he
      obtain ⟨o,_,he⟩:=Finset.mem_biUnion.mp he
      let p:=canonicalRoute (D.lift x)++actualOrderedLiftRoute o (D.lift u-D.lift x)
      have hp:e∈actualRouteReads D.rootR p:=by
        dsimp only [p]
        rw [routeReads_append]
        exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp he))
      let r:List Step:=List.replicate (2*L) (.inl D.axis)
      refine ⟨r++actualFirstHardExpandPath432 p,?_,?_⟩
      · rw [List.length_append,actualFirstHardExpandLength432]
        dsimp only [r,p]
        rw [List.length_replicate,List.length_append]
        have h1:=hRootLen x
        have h2:=hPairLen x u o
        omega
      · rw [routeReads_append,actualFirstNativeHardRootSpacing432]
        exact List.mem_append.mpr (Or.inr (hLift D.rootR p hp))
  · obtain ⟨d,_,he⟩:=Finset.mem_biUnion.mp he
    let p:=canonicalRoute (D.lift (D.member d))++List.replicate L (.inl D.axis)
    have hp:e∈actualRouteReads D.rootL p:=by
      dsimp only [p]
      rw [routeReads_append]
      exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp he))
    refine ⟨actualFirstHardExpandPath432 p,?_,hLift D.rootL p hp⟩
    rw [actualFirstHardExpandLength432]
    dsimp only [p]
    rw [List.length_append,List.length_replicate]
    have h:=hRootLen (D.member d)
    omega

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardQ1ReadReach432

/-! Exact retained source body ActualFirstNativeTreeGradientInsertion432 from first-hard-tree-native -/

/-! Quantitative actual native first physical tree edge Q1 insertion
using one local scalar potential (zero extended elsewhere). True
actual chosen root routes are retained, no canonical replacement.
Explicit local read defect δ is paid only on the actual tree path
reads, this edge, and the complete actual raw hard Q1 read roster. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstNativeTreeRootGradientDefect432(F:ActualAuxiliaryForestPaths n)
    (A:Cochain n)(φ:Site n→ℝ)(x:Site n)(δ:ℝ)(hδ:0≤δ)
    (hz:∀e∈actualRouteReads (F.root x) (F.route x),A e=0)
    (hRead:∀e∈actualRouteReads (F.root x) (F.route x),|(A-gradient φ) e|≤δ):
    |φ x-φ (F.root x)|≤(F.bound:ℝ)*δ:=by
  have hh:=actualSumSigned_readBound432 (A-gradient φ) (F.root x) (F.route x) δ hδ hRead
  rw [actualSumSigned_sub432,actualFirstNativeForestRouteReadZero432 F A x hz,
    signed_gradient,F.endpoint,zero_sub,abs_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast F.length_bound x) hδ)

theorem actualFirstNativeTreeEdgeGradientInsertion432(F:ActualAuxiliaryForestPaths n)
    (A:Cochain n)(φ:Site n→ℝ)(e:Link n)(δ:ℝ)(hδ:0≤δ)
    (hTree:∀x,∀q∈actualRouteReads (F.root x) (F.route x),A q=0)
    (hLocal:∀q∈actualOldColumnRawReads432 F e,|(A-gradient φ) q|≤δ):
    |A e-(φ (F.root (advance e.1 e.2))-φ (F.root e.1))|≤(2*(F.bound:ℝ)+1)*δ:=by
  have hL:∀q∈actualRouteReads (F.root e.1) (F.route e.1),|(A-gradient φ) q|≤δ:=by
    intro q hq
    apply hLocal
    unfold actualOldColumnRawReads432
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hq))
  have hR:∀q∈actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)),
      |(A-gradient φ) q|≤δ:=by
    intro q hq
    apply hLocal
    unfold actualOldColumnRawReads432
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hq))
  have hE:=hLocal e (by simp [actualOldColumnRawReads432])
  change |A e-(φ (advance e.1 e.2)-φ e.1)|≤δ at hE
  have h1:=actualFirstNativeTreeRootGradientDefect432 F A φ e.1 δ hδ (hTree e.1) hL
  have h2:=actualFirstNativeTreeRootGradientDefect432 F A φ (advance e.1 e.2) δ hδ (hTree _) hR
  calc
    _=|(A e-(φ (advance e.1 e.2)-φ e.1))+
      (φ (advance e.1 e.2)-φ (F.root (advance e.1 e.2)))-(φ e.1-φ (F.root e.1))|:=by congr 1;ring
    _≤|(A e-(φ (advance e.1 e.2)-φ e.1))+(φ (advance e.1 e.2)-φ (F.root (advance e.1 e.2)))|+
      |φ e.1-φ (F.root e.1)|:=abs_sub _ _
    _≤(2*(F.bound:ℝ)+1)*δ:=by
      linarith [abs_add_le (A e-(φ (advance e.1 e.2)-φ e.1))
        (φ (advance e.1 e.2)-φ (F.root (advance e.1 e.2)))]

variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualFirstNativeCrossingTreeEdgePrice432(hL:0<L)
    (F:ActualAuxiliaryForestPaths (N*2).val)(A:Cochain (N*2).val)(φ:Site (N*2).val→ℝ)
    (e:Link (N*2).val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:F.root e.1=actualFirstNativeHardRoot432 N cutF cutN D.rootL)
    (hRootR:F.root (advance e.1 e.2)=actualFirstNativeHardRoot432 N cutF cutN D.rootR)
    (δ:ℝ)(hδ:0≤δ)(Kpair:ℕ)
    (hTree:∀x,∀q∈actualRouteReads (F.root x) (F.route x),A q=0)
    (hLocal:∀q∈actualOldColumnRawReads432 F e,|(A-gradient φ) q|≤δ)
    (hLen:∀x u o,(actualOrderedLiftRoute o (D.lift u-D.lift x)).length≤Kpair)
    (hQ:∀q∈actualFirstNativeRecordRawHardReads432 N cutF cutN D,|(A-gradient φ) q|≤δ):
    |A e|≤|actualFirstReferenceNativeHardQ1432 N cutF cutN D A|+
      (2*(F.bound:ℝ)+1+2*(4*(Kpair:ℝ)+L))*δ:=by
  let B:=actualFirstReferenceNativeHardQ1432 N cutF cutN D
  have hp:=actualFirstNativeTreeEdgeGradientInsertion432 F A φ e δ hδ hTree hLocal
  have hq:=actualFirstReferenceNativeHardQ1LocalBound432 N cutF cutN hL D (A-gradient φ) Kpair δ hδ hLen hQ
  have hg:=actualFirstReferenceNativeHardQ1Gradient432 N cutF cutN hL D φ
  rw [actualFirstReferenceNativeHardQ1Sub432,hg,←hRootL,←hRootR] at hq
  let r:=φ (F.root (advance e.1 e.2))-φ (F.root e.1)
  change |A e-r|≤_ at hp
  change |B A-r|≤_ at hq
  calc
    _=|(A e-r)-(B A-r)+B A|:=by congr 1;ring
    _≤|(A e-r)-(B A-r)|+|B A|:=abs_add_le _ _
    _≤_:=by linarith [abs_sub (A e-r) (B A-r)]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeTreeEdgeGradientInsertion432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeCrossingTreeEdgePrice432

/-! Exact retained source body ActualFirstNativeTreeColumnCoverPrice432 from first-hard-tree-native -/

/-! Actual per-edge tree price by one real local cover potential,
not an independent gradient fit. The true forest endpoint routes,
this actual middle raw link, and the complete protected Q1 raw
two-half reads are all contained in the same local integer cover.
The curvature budget is the true native signed square-prefix cap,
to be populated by the original Wilson row sum. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstNativeTreeColumnReach432(F:ActualAuxiliaryForestPaths n)
    (e:Link n)(p:List Step)(hp:endSigned (F.root e.1) p=F.root (advance e.1 e.2))
    (q:Link n)(hq:q∈actualOldColumnRawReads432 F e):
    ∃w:List Step,w.length≤p.length+F.bound+1 ∧ q∈actualRouteReads (F.root e.1) w:=by
  classical
  unfold actualOldColumnRawReads432 at hq
  rcases Finset.mem_insert.mp hq with hq|hq
  · subst q
    refine ⟨F.route e.1++[.inl e.2],?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      have hh:=F.length_bound e.1
      omega
    · rw [routeReads_append,F.endpoint]
      exact List.mem_append.mpr (Or.inr (by simp [actualRouteReads,stepStoredLink]))
  · rcases Finset.mem_union.mp hq with hq|hq
    · exact ⟨F.route e.1,by have h:=F.length_bound e.1;omega,List.mem_toFinset.mp hq⟩
    · refine ⟨p++F.route (advance e.1 e.2),?_,?_⟩
      · rw [List.length_append]
        have h:=F.length_bound (advance e.1 e.2)
        omega
      · rw [routeReads_append,hp]
        exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp hq))

theorem actualFirstNativeSameRootTreeColumnCoverPrice432(F:ActualAuxiliaryForestPaths n)
    (A:Cochain n)(e:Link n)(hRoot:F.root (advance e.1 e.2)=F.root e.1)
    (P:ℕ)(hP:2*P<n)(hLen:F.bound+2≤P)
    (C:ℝ)(hC:0≤C)
    (hTree:∀x,∀q∈actualRouteReads (F.root x) (F.route x),A q=0)
    (hCap:ActualLocalPrefixSquareCap432 A (F.root e.1) (12*P+1) C):
    |A e|≤(2*(F.bound:ℝ)+1)*(((12*P+1:ℕ):ℝ)^2*C):=by
  let φ:=actualFirstNativeCoverPotential432 P A (F.root e.1)
  let δ:=((12*P+1:ℕ):ℝ)^2*C
  have hδ:0≤δ:=mul_nonneg (sq_nonneg _) hC
  have hLocal:∀q∈actualOldColumnRawReads432 F e,|(A-gradient φ) q|≤δ:=by
    intro q hq
    obtain ⟨p,hp,hq⟩:=actualFirstNativeTreeColumnReach432 F e [] (by simpa [endSigned] using hRoot.symm) q hq
    exact actualFirstNativeLocalCoverReadFromPath432 P hP A _ p (by simp at hp;omega) q hq C hC hCap
  have h:=actualFirstNativeTreeEdgeGradientInsertion432 F A φ e δ hδ hTree hLocal
  rw [hRoot,sub_self,sub_zero] at h
  exact h

variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualFirstNativeCrossingTreeColumnCoverPrice432(hL:0<L)
    (F:ActualAuxiliaryForestPaths (N*2).val)(A:Cochain (N*2).val)(e:Link (N*2).val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:F.root e.1=actualFirstNativeHardRoot432 N cutF cutN D.rootL)
    (hRootR:F.root (advance e.1 e.2)=actualFirstNativeHardRoot432 N cutF cutN D.rootR)
    (P Ppatch:ℕ)(hP:2*P<(N*2).val)
    (hLen:2*L+F.bound+2≤P)(hQLen:2*(4*Ppatch+8*Ppatch+2*L)+1≤P)
    (hPatch:∀x i,|D.lift x i|≤(Ppatch:ℤ))
    (C:ℝ)(hC:0≤C)
    (hTree:∀x,∀q∈actualRouteReads (F.root x) (F.route x),A q=0)
    (hCap:ActualLocalPrefixSquareCap432 A (F.root e.1) (12*P+1) C):
    |A e|≤|actualFirstReferenceNativeHardQ1432 N cutF cutN D A|+
      (2*(F.bound:ℝ)+1+2*(4*((8*Ppatch:ℕ):ℝ)+L))*(((12*P+1:ℕ):ℝ)^2*C):=by
  let φ:=actualFirstNativeCoverPotential432 P A (F.root e.1)
  let δ:=((12*P+1:ℕ):ℝ)^2*C
  have hδ:0≤δ:=mul_nonneg (sq_nonneg _) hC
  let r:List Step:=List.replicate (2*L) (.inl D.axis)
  have hEnd:endSigned (F.root e.1) r=F.root (advance e.1 e.2):=by
    rw [hRootL,hRootR]
    exact actualFirstNativeHardRootSpacing432 N cutF cutN D
  have hLocal:∀q∈actualOldColumnRawReads432 F e,|(A-gradient φ) q|≤δ:=by
    intro q hq
    obtain ⟨p,hp,hq⟩:=actualFirstNativeTreeColumnReach432 F e r hEnd q hq
    have hlen:r.length=2*L:=by simp [r]
    exact actualFirstNativeLocalCoverReadFromPath432 P hP A _ p (by omega) q hq C hC hCap
  obtain ⟨hRL,hPL⟩:=actualFirstNativeProtectedLiftLength432 N D Ppatch hPatch
  have hQ:∀q∈actualFirstNativeRecordRawHardReads432 N cutF cutN D,|(A-gradient φ) q|≤δ:=by
    intro q hq
    obtain ⟨p,hp,hq⟩:=actualFirstNativeHardQ1ReadReach432 N cutF cutN D (4*Ppatch) (8*Ppatch) hRL hPL q hq
    rw [←hRootL] at hq
    exact actualFirstNativeLocalCoverReadFromPath432 P hP A _ p (by omega) q hq C hC hCap
  exact actualFirstNativeCrossingTreeEdgePrice432 N cutF cutN hL F A φ e D hRootL hRootR
    δ hδ (8*Ppatch) hTree hLocal hPL hQ

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeSameRootTreeColumnCoverPrice432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeCrossingTreeColumnCoverPrice432
