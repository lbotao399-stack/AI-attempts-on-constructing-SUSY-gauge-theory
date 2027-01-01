import OriginalActualTypedSeedGeometry851
import OriginalActualSeedWalkCountGenerated851
import Mathlib.Tactic

/-! Literal connected seed sets meeting one original physical site.
The root is one of the actual labels with that site's halo incidence,
not an independently counted component position. For each edge of the
halo-overlap graph the next physical typed seed is in the proven native
ball. No externally supplied root or neighbor bound is used. -/
namespace XuGap.ActualTypedSeedBall851
open ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851 ActualSeedCoverWalk851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def seedBoundNat (L:ℕ)(R:ℝ):ℕ:=⌈16*(16*(L:ℝ)^4+5)*(1+R)^4⌉₊

omit [NeZero n] in theorem actualSeedBoundNat (L:ℕ)(hL:0<L)(hn:n=L*m)(x:NativeSite m)(R:ℝ)(hR:0≤R):
    (possibleSeedBall (n:=n) L hL x R).card≤seedBoundNat L R:=by
  have h:=actualTypedSeedBallCount (n:=n) L hL hn x R hR
  have hceil:16*(16*(L:ℝ)^4+5)*(1+R)^4≤(seedBoundNat L R:ℝ):=by
    unfold seedBoundNat
    exact Nat.le_ceil _
  exact_mod_cast h.trans hceil

def seedOverlapGraph (L:ℕ)(r:ℝ):SimpleGraph (AllSeed n m):=
  mixedPackingGraph944 (possibleSeedHalo L r)

def actualHitSeedSets (L:ℕ)(r:ℝ)(x:NativeSite m)(k:ℕ):Finset (Finset (AllSeed n m)):=by
  classical
  exact Finset.univ.powerset.filter fun S=>S.card=k ∧
    ((seedOverlapGraph L r).induce (↑S:Set (AllSeed n m))).Connected ∧
    ∃s∈S,x∈possibleSeedHalo L r s

/-- Complete exact count over every admissible typed connected physical
seed set, overcounting only by the already proven halo overlap graph. -/
theorem actualHitSeedCount (L:ℕ)(hL:0<L)(hn:n=L*m)(r:ℝ)(hr:0≤r)(x:NativeSite m)(k:ℕ)(hk:0<k):
    (actualHitSeedSets (n:=n) L r x k).card≤seedBoundNat L (500*r+2)*
      (seedBoundNat L (1000*r+4))^(2*k-2):=by
  classical
  let Lab:Finset (Finset (AllSeed n m)):=actualHitSeedSets L r x k
  let S:Lab→Finset (AllSeed n m):=fun l=>l.val
  let G:SimpleGraph (AllSeed n m):=seedOverlapGraph L r
  have hmem(l:Lab): (S l).card=k ∧ (G.induce (↑(S l):Set (AllSeed n m))).Connected ∧
      ∃s∈S l,x∈possibleSeedHalo L r s:=(Finset.mem_filter.mp l.property).2
  have hchoose:∀l:Lab,∃s∈S l,x∈possibleSeedHalo L r s:=fun l=>(hmem l).2.2
  choose root hroot hhit using hchoose
  let roots:=possibleSeedBall (n:=n) L hL x (500*r+2)
  let nbr:AllSeed n m→Finset (AllSeed n m):=fun s=>
    possibleSeedBall L hL (possibleSeedAnchor L hL s) (1000*r+4)
  have hRoots:roots.card≤seedBoundNat L (500*r+2):=
    actualSeedBoundNat L hL hn x _ (by positivity)
  have hN (s:AllSeed n m):(nbr s).card≤seedBoundNat L (1000*r+4):=
    actualSeedBoundNat L hL hn _ _ (by positivity)
  have hR(l:Lab):root l∈roots:=by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,actualSeedHaloAnchorNear L hL hn r _ x (hhit l)⟩
  have hAdj (s t:AllSeed n m)(h:G.Adj s t):t∈nbr s:=by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,actualSeedOverlapNeighborNear L hL hn r s t h.2⟩
  have h:=actualGeneratedSeedWalkCount G k _ _ hk S root (fun l=>(hmem l).1)
      hroot (fun l=>(hmem l).2.1) Subtype.val_injective roots nbr hRoots hN hR hAdj
  simpa [Lab] using h

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.actualSeedBoundNat
#print axioms XuGap.ActualTypedSeedBall851.actualHitSeedCount
