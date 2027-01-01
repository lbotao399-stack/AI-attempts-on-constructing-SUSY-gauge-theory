import OriginalActualTypedSeedBall851
import OriginalActualReplicaParent851
import OriginalActualNativeH2OwnerJoin851
import Mathlib.Tactic

/-! The literal possible typed seed has a genuine incident-site
list. Fine faces use the centered projected four vertices,
coarse noise uses the actual two endpoints, flags one site.
Their anchors and incident endpoints have one uniform native
distance bound, giving the actual root and neighbor rosters. -/
namespace XuGap.ActualTypedSeedBall851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851
 ActualReplicaParent851 ActualStoredFaceSelectorPrice851 ActualNativeH2OwnerJoin851 ActualNativeOwnerFineCount851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem parentAdvanceNear (L:ℕ)(hn:n=L*m)(x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent L (advance x j))≤1:=by
  classical
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨fun i=>if j=i∧crosses L x j then 1 else 0,?_,?_⟩
  · funext i
    rw [parentAdvance L hn x j i]
    by_cases h:j=i∧crosses L x j <;> simp [torusShift,h]
  · intro i
    change |if j=i∧crosses L x j then (1:ℤ) else 0|≤1
    split_ifs <;> norm_num

theorem coarseAdvanceNear (x:ActualFiniteSU2OverlapU01.Site m)(j:Fin 4):
    nativeSupDist (anchor x) (anchor (advance x j))≤1:=by
  classical
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨fun i=>if j=i then 1 else 0,?_,?_⟩
  · funext i
    have ha(u:ActualFiniteSU2OverlapU01.Site m)(k:Fin 4):anchor u k=((coord u k).val:ZMod m):=by
      fin_cases k <;> rfl
    simp only [torusShift,ha]
    rw [coordAdvance]
    by_cases h:j=i
    · simp only [h,if_true,Int.cast_one]
      have hv:(coord x i+1).val=((coord x i).val+1)%m:=by simp [Fin.val_add]
      rw [hv,ZMod.natCast_mod]
      norm_num
    · simp [h]
  · intro i
    change |if j=i then (1:ℤ) else 0|≤1
    split_ifs <;> norm_num

def possibleIncident (L:ℕ)(s:AllSeed n m):Finset (NativeSite m):=
  match s with
  | .inl p=>{nativeCenteredParent L p.1,
      nativeCenteredParent L (advance p.1 p.2.1),
      nativeCenteredParent L (advance p.1 p.2.2),
      nativeCenteredParent L (advance (advance p.1 p.2.1) p.2.2)}
  | .inr (.inl b)=>{anchor b.1,anchor (advance b.1 b.2)}
  | .inr (.inr x)=>{anchor x}

theorem actualPossibleIncidentNear (L:ℕ)(hL:0<L)(hn:n=L*m)(s:AllSeed n m)(x:NativeSite m)
    (hx:x∈possibleIncident L s):nativeSupDist (possibleSeedAnchor L hL s) x≤2:=by
  cases s with
  | inl p=>
    simp only [possibleIncident,Finset.mem_insert,Finset.mem_singleton] at hx
    simp only [possibleSeedAnchor,seedCode]
    rcases hx with h|h|h|h
    · subst x;rw [nativeSupSelf];norm_num
    · subst x;exact (parentAdvanceNear L hn p.1 p.2.1).trans (by norm_num)
    · subst x;exact (parentAdvanceNear L hn p.1 p.2.2).trans (by norm_num)
    · subst x
      exact (nativeSupTriangle _ (nativeCenteredParent L (advance p.1 p.2.1)) _).trans
        (by have h1:=parentAdvanceNear L hn p.1 p.2.1;have h2:=parentAdvanceNear L hn (advance p.1 p.2.1) p.2.2;omega)
  | inr q=>
    cases q with
    | inl b=>
      simp only [possibleIncident,Finset.mem_insert,Finset.mem_singleton] at hx
      simp only [possibleSeedAnchor,seedCode]
      rcases hx with h|h
      · subst x;rw [nativeSupSelf];norm_num
      · subst x;exact (coarseAdvanceNear b.1 b.2).trans (by norm_num)
    | inr s=>
      simp only [possibleIncident,Finset.mem_singleton] at hx
      subst x
      simp [possibleSeedAnchor,seedCode,nativeSupSelf]

def possibleSeedHalo (L:ℕ)(r:ℝ)(s:AllSeed n m):Finset (NativeSite m):=by
  classical exact Finset.univ.filter fun x=>∃y∈possibleIncident L s,(nativeSupDist y x:ℝ)≤500*r

theorem actualSeedHaloAnchorNear (L:ℕ)(hL:0<L)(hn:n=L*m)(r:ℝ)(s:AllSeed n m)(x:NativeSite m)
    (hx:x∈possibleSeedHalo L r s):(nativeSupDist x (possibleSeedAnchor L hL s):ℝ)≤500*r+2:=by
  obtain ⟨y,hy,hdy⟩:=(Finset.mem_filter.mp hx).2
  have ha:=actualPossibleIncidentNear L hL hn s y hy
  have ht:=nativeSupTriangle x y (possibleSeedAnchor L hL s)
  rw [nativeSupSymm x y,nativeSupSymm y (possibleSeedAnchor L hL s)] at ht
  exact (by exact_mod_cast ht : (nativeSupDist x (possibleSeedAnchor L hL s):ℝ)≤
    nativeSupDist y x+nativeSupDist (possibleSeedAnchor L hL s) y).trans
    (by linarith [(show (nativeSupDist (possibleSeedAnchor L hL s) y:ℝ)≤2 by exact_mod_cast ha)])

theorem actualSeedOverlapNeighborNear (L:ℕ)(hL:0<L)(hn:n=L*m)(r:ℝ)
    (s t:AllSeed n m)(h:¬Disjoint (possibleSeedHalo L r s) (possibleSeedHalo L r t)):
    (nativeSupDist (possibleSeedAnchor L hL s) (possibleSeedAnchor L hL t):ℝ)≤1000*r+4:=by
  obtain ⟨x,hxs,hxt⟩:=Finset.not_disjoint_iff.mp h
  have hs:=actualSeedHaloAnchorNear L hL hn r s x hxs
  have ht:=actualSeedHaloAnchorNear L hL hn r t x hxt
  have htri:=nativeSupTriangle (possibleSeedAnchor L hL s) x (possibleSeedAnchor L hL t)
  rw [nativeSupSymm (possibleSeedAnchor L hL s) x] at htri
  exact (by exact_mod_cast htri : (nativeSupDist (possibleSeedAnchor L hL s) (possibleSeedAnchor L hL t):ℝ)≤
    nativeSupDist x (possibleSeedAnchor L hL s)+nativeSupDist x (possibleSeedAnchor L hL t)).trans
    (by linarith)

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.parentAdvanceNear
#print axioms XuGap.ActualTypedSeedBall851.coarseAdvanceNear
#print axioms XuGap.ActualTypedSeedBall851.actualPossibleIncidentNear
#print axioms XuGap.ActualTypedSeedBall851.actualSeedHaloAnchorNear
#print axioms XuGap.ActualTypedSeedBall851.actualSeedOverlapNeighborNear
