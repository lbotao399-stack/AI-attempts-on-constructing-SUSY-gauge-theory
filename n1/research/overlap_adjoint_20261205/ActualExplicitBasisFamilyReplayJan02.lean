import ActualExplicitNativeProvenanceFiberBridgeJan02

/-! Genuine original first-set chains on disjoint physical
component fibers. Local first sets are the ones at retained
original numbered roles. The proof does not replace the old
global remainder chain by independent products. -/
namespace ActualExplicitBasisFamilyReplayJan02
open ActualExplicitProvenanceChainFiberJan02
variable {A X Γ:Type} [DecidableEq A] [DecidableEq X] [DecidableEq Γ]
variable {n:ℕ}(component:Fin n→Γ)(first:Fin n→Finset A)
variable (physicalSite:A→X)(support:Γ→Finset X)

theorem firstSetsDisjointJan02
    (sameFiber:∀i j,i≠j→component i=component j→Disjoint (first i) (first j))
    (physical:∀i a,a∈first i→physicalSite a∈support (component i))
    (separate:∀c d,c≠d→Disjoint (support c) (support d)):
    ∀i j,i≠j→Disjoint (first i) (first j):=by
  intro i j hn
  by_cases he:component i=component j
  · exact sameFiber i j hn he
  · rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.disjoint_left.mp (separate _ _ he)) (physical i a ha) (physical j a hb)

theorem actualFirstsChainJan02
    (sameFiber:∀i j,i≠j→component i=component j→Disjoint (first i) (first j))
    (physical:∀i a,a∈first i→physicalSite a∈support (component i))
    (separate:∀c d,c≠d→Disjoint (support c) (support d)):
    valid (basisUnion (List.ofFn first)) (fromFirst (List.ofFn first)):=by
  apply fromFirst_valid
  rw [List.pairwise_ofFn]
  intro i j hij
  exact firstSetsDisjointJan02 component first physicalSite support sameFiber physical separate
    i j (ne_of_lt hij)

end ActualExplicitBasisFamilyReplayJan02
