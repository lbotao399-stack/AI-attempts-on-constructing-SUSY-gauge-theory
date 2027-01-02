import ActualOldNativeBareCutProjectionPaths432
import ActualOldNativeWeakPhysicalGeometry432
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
