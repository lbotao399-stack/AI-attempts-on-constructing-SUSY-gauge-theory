import ActualOldE1E2GroupedBarePathRoster

/-! Actual signed old native path range and complete stored raw
read-ball containment. Repeated routes and wrap are retained.
This source uses the existing old MicroscopicRows Step/move,
not the target Paper lattice or endpoint metric replacement. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldRouteEnd432:Site n→List Step→Site n
  | x,[]=>x
  | x,s::p=>actualOldRouteEnd432 (move x s) p

theorem actualOldRouteEndAppend432(x:Site n)(p q:List Step):
    actualOldRouteEnd432 x (p++q)=actualOldRouteEnd432 (actualOldRouteEnd432 x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>exact ih (move x s)

theorem actualOldRouteReadAppend432(x:Site n)(p q:List Step):
    actualOldRouteRead x (p++q)=actualOldRouteRead x p++
      actualOldRouteRead (actualOldRouteEnd432 x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [List.cons_append,actualOldRouteRead,actualOldRouteEnd432,ih]

theorem actualOldRouteReadMemAll432(x:Site n)(p:List Step)(R:ℕ)
    (hl:p.length≤R)(e:Link n)(he:e∈actualOldRouteRead x p):
    e∈actualOldAllRouteReads x R:=by
  unfold actualOldAllRouteReads
  apply Finset.mem_biUnion.mpr
  refine ⟨p.length,Finset.mem_range.mpr (by omega),?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨p.get,Finset.mem_univ _,?_⟩
  simpa [List.ofFn_get] using (List.mem_toFinset.mpr he)

theorem actualOldAllRouteReadsMono432(x:Site n){R S:ℕ}(h:R≤S):
    actualOldAllRouteReads x R⊆actualOldAllRouteReads x S:=by
  intro e he
  unfold actualOldAllRouteReads at he
  obtain ⟨r,hr,he⟩:=Finset.mem_biUnion.mp he
  obtain ⟨p,hp,he⟩:=Finset.mem_biUnion.mp he
  exact actualOldRouteReadMemAll432 x (List.ofFn p) S
    (by simp;have hh:=Finset.mem_range.mp hr;omega) e (List.mem_toFinset.mp he)

theorem actualOldAllRouteReadsPrefix432(x:Site n)(p:List Step)(R S:ℕ)
    (hl:p.length≤R):
    actualOldAllRouteReads (actualOldRouteEnd432 x p) S⊆actualOldAllRouteReads x (R+S):=by
  intro e he
  unfold actualOldAllRouteReads at he
  obtain ⟨r,hr,he⟩:=Finset.mem_biUnion.mp he
  obtain ⟨q,hq,he⟩:=Finset.mem_biUnion.mp he
  apply actualOldRouteReadMemAll432 x (p++List.ofFn q) (R+S)
  · rw [List.length_append,List.length_ofFn]
    have hh:=Finset.mem_range.mp hr
    omega
  · rw [actualOldRouteReadAppend432]
    exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp he))

def actualOldRouteReach432(x y:Site n)(R:ℕ):Prop:=
  ∃p:List Step,p.length≤R∧actualOldRouteEnd432 x p=y

theorem actualOldRouteReachMono432(x y:Site n){R S:ℕ}(h:R≤S)
    (hr:actualOldRouteReach432 x y R):actualOldRouteReach432 x y S:=by
  obtain ⟨p,hp,he⟩:=hr
  exact ⟨p,hp.trans h,he⟩

theorem actualOldRouteReachTrans432(x y z:Site n)(R S:ℕ)
    (h:actualOldRouteReach432 x y R)(h':actualOldRouteReach432 y z S):
    actualOldRouteReach432 x z (R+S):=by
  obtain ⟨p,hp,he⟩:=h
  obtain ⟨q,hq,hf⟩:=h'
  exact ⟨p++q,by rw [List.length_append];omega,
    by rw [actualOldRouteEndAppend432,he,hf]⟩

/-- A true finite block read source on the literal raw old row
ball. This exposes both locality and structural off-range zero
for exact finite products. No projection gap is assumed. -/
structure ActualOldBlockRange432 (A:Config n→Op n)(R:ℕ):Prop where
  local:∀U V x y,(∀e∈actualOldAllRouteReads x R,U e=V e)→
    actualOldSiteBlock (A U) x y=actualOldSiteBlock (A V) x y
  zero:∀U x y,¬actualOldRouteReach432 x y R→actualOldSiteBlock (A U) x y=0

namespace ActualOldBlockRange432
open scoped Matrix BigOperators
variable {A B:Config n→Op n}{R S:ℕ}

theorem mono(h:ActualOldBlockRange432 A R)(hrs:R≤S):ActualOldBlockRange432 A S where
  local U V x y hr:=h.local U V x y
    (fun e he=>hr e (actualOldAllRouteReadsMono432 x hrs he))
  zero U x y hn:=h.zero U x y (fun hr=>hn (actualOldRouteReachMono432 x y hrs hr))

theorem mul(hA:ActualOldBlockRange432 A R)(hB:ActualOldBlockRange432 B S):
    ActualOldBlockRange432 (fun U=>A U*B U) (R+S) where
  local U V x y h:=by
    rw [actualOldSiteBlockMul,actualOldSiteBlockMul]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz:actualOldRouteReach432 x z R
    · obtain ⟨p,hp,he⟩:=hz
      have ha:=hA.local U V x z (fun e he=>h e
        (actualOldAllRouteReadsMono432 x (by omega : R≤R+S) he))
      have hb:=hB.local U V z y (fun e he'=>h e
        (actualOldAllRouteReadsPrefix432 x p R S hp e (by simpa [he] using he')))
      rw [ha,hb]
    · rw [hA.zero U x z hz,hA.zero V x z hz,zero_mul,zero_mul]
  zero U x y hn:=by
    rw [actualOldSiteBlockMul]
    apply Finset.sum_eq_zero
    intro z _
    by_cases ha:actualOldRouteReach432 x z R
    · rw [hB.zero U z y (fun hb=>hn (actualOldRouteReachTrans432 x z y R S ha hb)),mul_zero]
    · rw [hA.zero U x z ha,zero_mul]

theorem add(hA:ActualOldBlockRange432 A R)(hB:ActualOldBlockRange432 B R):
    ActualOldBlockRange432 (fun U=>A U+B U) R where
  local U V x y h:=by
    change actualOldSiteBlock (A U) x y+actualOldSiteBlock (B U) x y=
      actualOldSiteBlock (A V) x y+actualOldSiteBlock (B V) x y
    rw [hA.local U V x y h,hB.local U V x y h]
  zero U x y h:=by
    change actualOldSiteBlock (A U) x y+actualOldSiteBlock (B U) x y=0
    rw [hA.zero U x y h,hB.zero U x y h,zero_add]

theorem scale(hA:ActualOldBlockRange432 A R)(c:ℂ):
    ActualOldBlockRange432 (fun U=>c • A U) R where
  local U V x y h:=by
    change c • actualOldSiteBlock (A U) x y=c • actualOldSiteBlock (A V) x y
    rw [hA.local U V x y h]
  zero U x y h:=by
    change c • actualOldSiteBlock (A U) x y=0
    rw [hA.zero U x y h,smul_zero]

theorem spin(T:Matrix (Fin 4) (Fin 4) ℂ):
    ActualOldBlockRange432 (fun _:Config n=>liftSpin T) 0 where
  local _ _ _ _ _:=rfl
  zero U x y hn:=by
    have hxy:x≠y:=fun e=>hn ⟨[],by simp,by simpa [actualOldRouteEnd432,e]⟩
    ext i j
    simp [actualOldSiteBlock,liftSpin,hxy]

theorem one:ActualOldBlockRange432 (fun _:Config n=>(1:Op n)) 0 where
  local _ _ _ _ _:=rfl
  zero U x y hn:=by
    have hxy:x≠y:=fun e=>hn ⟨[],by simp,by simpa [actualOldRouteEnd432,e]⟩
    ext i j
    simp [actualOldSiteBlock,Matrix.one_apply,hxy]

theorem pow(h:ActualOldBlockRange432 A R):
    ∀k:ℕ,ActualOldBlockRange432 (fun U=>(A U)^k) (k*R)
  | 0=>by simpa using (one (n:=n))
  | k+1=>by
    simpa only [pow_succ',Nat.succ_mul,Nat.add_comm] using mul h (pow h k)

end ActualOldBlockRange432
end
end XuGap.ActualMicroscopicRowsU01
