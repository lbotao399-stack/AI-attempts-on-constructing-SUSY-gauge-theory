import ActualOldNativeBareCutProjectionPaths432
import OriginalActualNativeGroupedPathPrice851
import Mathlib.Data.ZMod.ValMinAbs

/-! Literal coordAdvance from OriginalActualReplicaParent851, before
unrelated crossing and replica records. -/
namespace XuGap.ActualReplicaParent851
open ActualFiniteSU2OverlapU01
variable {n:ℕ}[NeZero n]
theorem coordAdvance (x:Site n)(j i:Fin 4):
    coord (advance x j) i=if j=i then coord x i+1 else coord x i:=by
  fin_cases j <;> fin_cases i <;> simp [coord,advance]
end XuGap.ActualReplicaParent851
#print axioms XuGap.ActualReplicaParent851.coordAdvance
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldNativeCoord432(x:Site n)(j:Fin 4):ZMod n:=((coord x j).val:ZMod n)

theorem actualOldNativeCoordAdvance432(x:Site n)(i j:Fin 4):
    actualOldNativeCoord432 (advance x i) j=
      actualOldNativeCoord432 x j+if i=j then 1 else 0:=by
  unfold actualOldNativeCoord432
  rw [coordAdvance]
  by_cases h:i=j
  · subst j
    simp [Fin.val_add,Fin.val_one,ZMod.natCast_mod]
  · simp [h]

theorem actualOldNativeCoordRetreat432(x:Site n)(i j:Fin 4):
    actualOldNativeCoord432 (retreat x i) j=
      actualOldNativeCoord432 x j-(if i=j then 1 else 0):=by
  have h:=actualOldNativeCoordAdvance432 (retreat x i) i j
  rw [advance_retreat] at h
  exact eq_sub_of_add_eq h.symm

theorem actualOldNativeCoordEndSigned432(x:Site n)(p:List Step)(j:Fin 4):
    actualOldNativeCoord432 (endSigned x p) j=
      actualOldNativeCoord432 x j+(signedNet p j:ZMod n):=by
  induction p generalizing x with
  | nil => simp [endSigned,signedNet]
  | cons s p ih =>
    change actualOldNativeCoord432 (endSigned (stepEnd x s) p) j=_
    rw [ih]
    cases s with
    | inl i =>
      rw [show stepEnd x (.inl i)=advance x i from rfl,actualOldNativeCoordAdvance432]
      by_cases h:i=j <;> simp [signedNet,h,List.count_cons] <;> push_cast <;> ring
    | inr i =>
      rw [show stepEnd x (.inr i)=retreat x i from rfl,actualOldNativeCoordRetreat432]
      by_cases h:i=j <;> simp [signedNet,h,List.count_cons] <;> push_cast <;> ring

end
end Step17Source.Occupied.Marked
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
local instance b1WeakBEqStep : BEq Step := instBEqOfDecidableEq
theorem actualOldNativeWeakSupTriangle432 {n:ℕ}[NeZero n](x y z:NativeSite n):
    nativeSupDist x z≤nativeSupDist x y+nativeSupDist y z:=by
  classical
  obtain ⟨r,hr,hR⟩:=nativeSupSpec x y
  obtain ⟨s,hs,hS⟩:=nativeSupSpec y z
  have hRZ:torusShift x (fun i=>r i+s i)=z:=by
    funext i
    have hx:=congrFun hr i
    have hy:=congrFun hs i
    simp only [torusShift] at hx hy ⊢
    rw [Int.cast_add,←add_assoc,hx,hy]
  exact Nat.find_min' (existsRadius x z) ⟨fun i=>r i+s i,hRZ,fun i=>
    (abs_add_le _ _).trans (by exact_mod_cast add_le_add (hR i) (hS i))⟩

theorem actualOldNativeWeakSupSymm432 {n:ℕ}[NeZero n](x y:NativeSite n):
    nativeSupDist x y=nativeSupDist y x:=by
  classical
  have h(a b:NativeSite n):nativeSupDist a b≤nativeSupDist b a:=by
    obtain ⟨r,hr,hR⟩:=nativeSupSpec b a
    have he:torusShift a (fun i=> -r i)=b:=by
      funext i
      have hx:=congrFun hr i
      simp only [torusShift] at hx ⊢
      rw [Int.cast_neg,←hx,add_neg_cancel_right]
    exact Nat.find_min' (existsRadius a b) ⟨fun i=> -r i,he,fun i=>by simpa only [abs_neg] using hR i⟩
  exact le_antisymm (h x y) (h y x)

theorem actualOldNativeStoredReadPrefix432 {n:ℕ}[NeZero n](x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step)
    (e:Link n)(he:e∈actualRouteReads x p):
    ∃v:List Step,v.length≤p.length∧endSigned x v=e.1:=by
  induction p generalizing x with
  | nil => simp [actualRouteReads] at he
  | cons s p ih =>
    simp only [actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · subst e
      cases s with
      | inl j => exact ⟨[],by simp,by simp [endSigned,stepStoredLink]⟩
      | inr j => exact ⟨[.inr j],by simp,by simp [endSigned,stepEnd,stepStoredLink]⟩
    · obtain ⟨v,hv,hend⟩:=ih (stepEnd x s) he
      exact ⟨s::v,by simp only [List.length_cons];omega,by simpa [endSigned] using hend⟩

theorem actualOldNativeWeakSignedNetLength432(p:List Step)(i:Fin 4):
    |signedNet p i|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:=List.count_le_length (a:=(Sum.inl i : Step)) (l:=p)
  have hm:=List.count_le_length (a:=(Sum.inr i : Step)) (l:=p)
  have hp':(p.count (.inl i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hp
  have hm':(p.count (.inr i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hm
  have hp0:0≤(p.count (.inl i):ℤ):=by positivity
  have hm0:0≤(p.count (.inr i):ℤ):=by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actualOldNativeWeakEndpointRadius432 {n:ℕ}[NeZero n](x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step):
    nativeSupDist (toNativeSite x) (toNativeSite (endSigned x p))≤p.length:=by
  classical
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨signedNet p,?_,?_⟩
  · funext j
    unfold torusShift
    simpa [toNativeSite,actualOldNativeCoord432] using
      (actualOldNativeCoordEndSigned432 x p j).symm
  · exact actualOldNativeWeakSignedNetLength432 p

theorem actualOldNativeWeakReadRadius432 {n:ℕ}[NeZero n](x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step)
    (e:Link n)(he:e∈actualRouteReads x p):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤p.length:=by
  obtain ⟨v,hv,hend⟩:=actualOldNativeStoredReadPrefix432 x p e he
  rw [←hend]
  exact (actualOldNativeWeakEndpointRadius432 x v).trans hv

end Step17Source.Occupied.Marked
end
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

abbrev ActualOldNativeBareFiber432:=Fin 4×Fin 3
def actualOldNativeBareSiteBlock432(A:Op n)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    Matrix ActualOldNativeBareFiber432 ActualOldNativeBareFiber432 ℂ:=
  fun i j=>A (x,i.1,i.2) (y,j.1,j.2)

theorem actualOldNativeBareSiteBlockMul432(A B:Op n)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    actualOldNativeBareSiteBlock432 (A*B) x y=
      ∑z:XuGap.ActualFiniteSU2OverlapU01.Site n,actualOldNativeBareSiteBlock432 A x z*actualOldNativeBareSiteBlock432 B z y:=by
  ext i j
  simp only [actualOldNativeBareSiteBlock432,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

def actualOldNativeBareBlockDist432(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):ℕ:=nativeSupDist (toNativeSite x) (toNativeSite y)

structure ActualOldNativeBareBlockRange432 (A:Config n→Op n)(R:ℕ):Prop where
  localEq:∀U V x y,(∀e:Link n,actualOldNativeBareBlockDist432 x e.1≤R→U e=V e)→
    actualOldNativeBareSiteBlock432 (A U) x y=actualOldNativeBareSiteBlock432 (A V) x y
  zero:∀U x y,R<actualOldNativeBareBlockDist432 x y→actualOldNativeBareSiteBlock432 (A U) x y=0

namespace ActualOldNativeBareBlockRange432
variable {A B:Config n→Op n}{R S:ℕ}
theorem mono(h:ActualOldNativeBareBlockRange432 A R)(hRS:R≤S):ActualOldNativeBareBlockRange432 A S where
  localEq U V x y hUV:=h.localEq U V x y (fun e he=>hUV e (he.trans hRS))
  zero U x y hy:=h.zero U x y (hRS.trans_lt hy)
theorem mul(hA:ActualOldNativeBareBlockRange432 A R)(hB:ActualOldNativeBareBlockRange432 B S):
    ActualOldNativeBareBlockRange432 (fun U=>A U*B U) (R+S) where
  localEq U V x y h:=by
    rw [actualOldNativeBareSiteBlockMul432,actualOldNativeBareSiteBlockMul432]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz:actualOldNativeBareBlockDist432 x z≤R
    · rw [hA.localEq U V x z (fun e he=>h e (by omega))]
      have hb:=hB.localEq U V z y (fun e he=>h e
        (le_trans (actualOldNativeWeakSupTriangle432 _ _ _) (add_le_add hz he)))
      rw [hb]
    · rw [hA.zero U x z (lt_of_not_ge hz),hA.zero V x z (lt_of_not_ge hz),zero_mul,zero_mul]
  zero U x y h:=by
    rw [actualOldNativeBareSiteBlockMul432]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz:actualOldNativeBareBlockDist432 x z≤R
    · have hzy:S<actualOldNativeBareBlockDist432 z y:=by
        have ht:=actualOldNativeWeakSupTriangle432 (toNativeSite x) (toNativeSite z) (toNativeSite y)
        change actualOldNativeBareBlockDist432 x y≤actualOldNativeBareBlockDist432 x z+actualOldNativeBareBlockDist432 z y at ht
        omega
      rw [hB.zero U z y hzy,mul_zero]
    · rw [hA.zero U x z (lt_of_not_ge hz),zero_mul]
theorem add(hA:ActualOldNativeBareBlockRange432 A R)(hB:ActualOldNativeBareBlockRange432 B R):
    ActualOldNativeBareBlockRange432 (fun U=>A U+B U) R where
  localEq U V x y h:=by
    change actualOldNativeBareSiteBlock432 (A U) x y+actualOldNativeBareSiteBlock432 (B U) x y=
      actualOldNativeBareSiteBlock432 (A V) x y+actualOldNativeBareSiteBlock432 (B V) x y
    rw [hA.localEq U V x y h,hB.localEq U V x y h]
  zero U x y h:=by
    change actualOldNativeBareSiteBlock432 (A U) x y+actualOldNativeBareSiteBlock432 (B U) x y=0
    rw [hA.zero U x y h,hB.zero U x y h,zero_add]
theorem scale(hA:ActualOldNativeBareBlockRange432 A R)(c:ℂ):
    ActualOldNativeBareBlockRange432 (fun U=>c • A U) R where
  localEq U V x y h:=by
    change c • actualOldNativeBareSiteBlock432 (A U) x y=c • actualOldNativeBareSiteBlock432 (A V) x y
    rw [hA.localEq U V x y h]
  zero U x y h:=by
    change c • actualOldNativeBareSiteBlock432 (A U) x y=0
    rw [hA.zero U x y h,smul_zero]
theorem selfDist(x:XuGap.ActualFiniteSU2OverlapU01.Site n):actualOldNativeBareBlockDist432 x x=0:=by
  have h:=actualOldNativeWeakEndpointRadius432 x []
  change actualOldNativeBareBlockDist432 x x≤0 at h
  exact Nat.eq_zero_of_le_zero h
theorem one:ActualOldNativeBareBlockRange432 (fun _:Config n=>(1:Op n)) 0 where
  localEq _ _ _ _ _:=rfl
  zero U x y h:=by
    have hxy:x≠y:=fun e=>by subst y;rw [selfDist] at h;omega
    ext i j
    simp [actualOldNativeBareSiteBlock432,Matrix.one_apply,hxy]
theorem spin(T:Matrix (Fin 4) (Fin 4) ℂ):ActualOldNativeBareBlockRange432 (fun _:Config n=>liftSpin T) 0 where
  localEq _ _ _ _ _:=rfl
  zero U x y h:=by
    have hxy:x≠y:=fun e=>by subst y;rw [selfDist] at h;omega
    ext i j
    simp [actualOldNativeBareSiteBlock432,liftSpin,hxy]
theorem pow(h:ActualOldNativeBareBlockRange432 A R):
    ∀k:ℕ,ActualOldNativeBareBlockRange432 (fun U=>(A U)^k) (k*R)
  | 0=>by simpa using (one (n:=n))
  | k+1=>by
    simpa only [pow_succ',Nat.succ_mul,Nat.add_comm] using mul h (pow h k)
theorem sum {T:Type}[DecidableEq T](s:Finset T)(A:T→Config n→Op n)(R:ℕ)
    (h:∀i∈s,ActualOldNativeBareBlockRange432 (A i) R):
    ActualOldNativeBareBlockRange432 (fun U=>∑i∈s,A i U) R:=by
  induction s using Finset.induction_on with
  | empty=>
    refine ⟨?_,?_⟩
    · intros; simp
    · intros; simp only [Finset.sum_empty]; rfl
  | @insert i s hi ih=>
    simpa only [Finset.sum_insert hi] using add
      (h i (Finset.mem_insert_self _ _)) (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
end ActualOldNativeBareBlockRange432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeBareBlockRange432.mul
#print axioms Step17Source.Occupied.Marked.ActualOldNativeBareBlockRange432.pow
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
open ActualOldNativeBareBlockRange432

theorem actualOldNativeBareAdvanceDist432(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(μ:Fin 4):
    actualOldNativeBareBlockDist432 x (advance x μ)≤1:=by
  simpa [actualOldNativeBareBlockDist432,endSigned,stepEnd] using
    actualOldNativeWeakEndpointRadius432 x [Sum.inl μ]
theorem actualOldNativeBareRetreatDist432(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(μ:Fin 4):
    actualOldNativeBareBlockDist432 x (retreat x μ)≤1:=by
  simpa [actualOldNativeBareBlockDist432,endSigned,stepEnd] using
    actualOldNativeWeakEndpointRadius432 x [Sum.inr μ]

theorem actualOldNativeBareCutShiftRange432(cut:NativeSite n)(μ:Fin 4):
    ActualOldNativeBareBlockRange432 (fun U=>actualOldNativeBareCutShift432 cut U μ) 1 where
  localEq U V x y h:=by
    ext i j
    unfold actualOldNativeBareSiteBlock432 actualOldNativeBareCutShift432
    rw [h (x,μ) (by rw [selfDist];omega)]
  zero U x y h:=by
    have hy:y≠advance x μ:=fun e=>by subst y;have hh:=actualOldNativeBareAdvanceDist432 x μ;omega
    ext i j
    simp [actualOldNativeBareSiteBlock432,actualOldNativeBareCutShift432,hy]
theorem actualOldNativeBareCutShiftAdjRange432(cut:NativeSite n)(μ:Fin 4):
    ActualOldNativeBareBlockRange432 (fun U=>star (actualOldNativeBareCutShift432 cut U μ)) 1 where
  localEq U V x y h:=by
    ext i j
    change star (actualOldNativeBareCutShift432 cut U μ (y,j.1,j.2) (x,i.1,i.2))=
      star (actualOldNativeBareCutShift432 cut V μ (y,j.1,j.2) (x,i.1,i.2))
    by_cases hx:x=advance y μ
    · have hp:y=retreat x μ:=by rw [hx,retreat_advance]
      have hy:U (y,μ)=V (y,μ):=h _ (by rw [hp];exact actualOldNativeBareRetreatDist432 x μ)
      simp only [actualOldNativeBareCutShift432,hy]
    · simp [actualOldNativeBareCutShift432,hx]
  zero U x y h:=by
    have hx:x≠advance y μ:=by
      intro he
      have hp:y=retreat x μ:=by rw [he,retreat_advance]
      rw [hp] at h
      exact (not_lt_of_ge (actualOldNativeBareRetreatDist432 x μ)) h
    ext i j
    change star (actualOldNativeBareCutShift432 cut U μ (y,j.1,j.2) (x,i.1,i.2))=0
    simp [actualOldNativeBareCutShift432,hx]

theorem actualOldNativeBareCutHRange432(cut:NativeSite n):
    ActualOldNativeBareBlockRange432 (actualOldNativeBareCutH432 cut) 1:=by
  have hLap(μ:Fin 4):ActualOldNativeBareBlockRange432
      (fun U=>1-(1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ+
        star (actualOldNativeBareCutShift432 cut U μ))) 1:=by
    simpa only [sub_eq_add_neg,←neg_smul] using add ((one (n:=n)).mono (by omega : 0≤1))
      ((add (actualOldNativeBareCutShiftRange432 cut μ) (actualOldNativeBareCutShiftAdjRange432 cut μ)).scale (-(1/2:ℂ)))
  have hDiff(μ:Fin 4):ActualOldNativeBareBlockRange432
      (fun U=>(1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ-
        star (actualOldNativeBareCutShift432 cut U μ))) 1:=by
    simpa only [sub_eq_add_neg,neg_one_smul] using
      (add (actualOldNativeBareCutShiftRange432 cut μ) ((actualOldNativeBareCutShiftAdjRange432 cut μ).scale (-1))).scale (1/2)
  have h(μ:Fin 4):ActualOldNativeBareBlockRange432
      (fun U=>(1-(1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ+
        star (actualOldNativeBareCutShift432 cut U μ)))+liftSpin (gammaSpin μ)*
        ((1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ-
        star (actualOldNativeBareCutShift432 cut U μ)))) 1:=
    add (hLap μ) (by simpa using mul (spin (n:=n) (gammaSpin μ)) (hDiff μ))
  have hX:=add (((one (n:=n)).scale (-1)).mono (by omega : 0≤1)) (sum Finset.univ _ 1 (fun i _=>h i))
  unfold actualOldNativeBareCutH432 chir
  simpa only [neg_one_smul,zero_add] using mul (spin (n:=n) gradingSpin) hX

theorem actualOldNativeBareCutSlackRange432(cut:NativeSite n):
    ActualOldNativeBareBlockRange432 (actualOldNativeBareCutSlack432 cut) 2:=by
  unfold actualOldNativeBareCutSlack432 slack
  simpa only [sub_eq_add_neg,←neg_smul] using
    add ((one (n:=n)).mono (by omega : 0≤2)) (((actualOldNativeBareCutHRange432 cut).pow 2).scale (-(1/256:ℂ)))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutHRange432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutSlackRange432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
theorem actualOldNativeBareDistanceLeBlockDist432(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    actualOldNativeBareDistance432 x y≤actualOldNativeBareBlockDist432 x y:=by
  unfold actualOldNativeBareDistance432 actualOldNativeBareBlockDist432
  obtain ⟨r,hr,hR⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
  apply Finset.sup_le
  intro i _
  have hi:=congrFun hr i
  simp only [torusShift] at hi
  let a:=toNativeSite x i-toNativeSite y i
  have he:((a.valMinAbs:ℤ):ZMod n)=((-(r i):ℤ):ZMod n):=by
    rw [ZMod.coe_valMinAbs,Int.cast_neg]
    dsimp [a]
    rw [←hi]
    abel
  have h:=ZMod.natAbs_min_of_le_div_two n a.valMinAbs (-(r i)) he (ZMod.natAbs_valMinAbs_le a)
  have hh:(r i).natAbs≤nativeSupDist (toNativeSite x) (toNativeSite y):=by
    have hhR:=hR i
    rw [Int.abs_eq_natAbs] at hhR
    exact_mod_cast hhR
  have h':a.valMinAbs.natAbs≤(r i).natAbs:=by simpa only [Int.natAbs_neg] using h
  exact h'.trans hh

theorem actualOldNativeBareHullIncludes432(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)(rad R:ℕ)(hR:R≤rad+2)(e:Link n)
    (he:actualOldNativeBareBlockDist432 x e.1≤R):
    e∈actualOldNativeBareHullRead432 rad x y:=by
  simp only [actualOldNativeBareHullRead432,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  exact Or.inl ((actualOldNativeBareDistanceLeBlockDist432 x e.1).trans (he.trans hR))

theorem actualOldNativeBareCutCappedPowerBlockLocal432(cut:NativeSite n)(U V:Config n)
    (k:ℕ)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)(hUV:∀e∈actualOldNativeBareHullRead432 (2*k) x y,U e=V e):
    actualOldNativeBareSiteBlock432 (actualOldNativeBareCutCappedPower432 cut U k) x y=
      actualOldNativeBareSiteBlock432 (actualOldNativeBareCutCappedPower432 cut V k) x y:=by
  have hh:=((actualOldNativeBareCutSlackRange432 cut).pow k).localEq U V x y
    (fun e he=>hUV e (actualOldNativeBareHullIncludes432 x y (2*k) (k*2) (by omega) e he))
  have hHS:actualOldNativeBareSiteBlockHSsq432 ((actualOldNativeBareCutSlack432 cut U)^k) x y=
      actualOldNativeBareSiteBlockHSsq432 ((actualOldNativeBareCutSlack432 cut V)^k) x y:=by
    unfold actualOldNativeBareSiteBlockHSsq432
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z:ℂ=>‖z‖^2) (congrFun (congrFun hh i) j)
  unfold actualOldNativeBareSiteBlock432 actualOldNativeBareCutCappedPower432 actualOldNativeBareCappedBlocks432
  simp only [hHS]
  funext i j
  rw [show ((actualOldNativeBareCutSlack432 cut U)^k) (x,i.1,i.2) (y,j.1,j.2)=
    ((actualOldNativeBareCutSlack432 cut V)^k) (x,i.1,i.2) (y,j.1,j.2) from congrFun (congrFun hh i) j]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutCappedPowerBlockLocal432
