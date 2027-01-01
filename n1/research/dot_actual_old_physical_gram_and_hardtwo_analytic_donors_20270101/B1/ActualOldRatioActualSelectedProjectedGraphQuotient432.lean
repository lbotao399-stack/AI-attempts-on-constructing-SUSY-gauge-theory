import ActualOldRatioOriginalProjectedGraphQuotient432
import ActualOldOrdinaryProjectedGraphAdapter432

/-! Exact actual selected physical graph in its operative
old ordinary-to-author adapter interface. This also
permits the already registered B owner hull and other
actual output-only support: they are part of the supplied
literal Read, never newly added after quotient.
Two different selected ratio subset rosters may be
contracted only when their actual projected supports
satisfy the true quotient premises. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{V V':Type}
variable (L:ℕ)(cut:Paper.Lattice N)
variable (Read:V→ActualOutputDecoratedRead N M)
variable (Read':V'→ActualOutputDecoratedRead N M)
local notation "s"=>fun v=>projectedDecoratedSupport N M L cut (Read v)
local notation "t"=>fun v=>projectedDecoratedSupport N M L cut (Read' v)

theorem actualOldRatioSelectedProjectedReachIff432(i j:V):
    (actualProjectedDecoratedComponents N M L cut Read).Reachable i j↔
      actualOldPhysicalOverlapReach432 s i j:=by
  classical
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil=>exact Relation.ReflTransGen.refl
    | cons ha rest ih=>
      have hd:¬Disjoint (s _) (s _):=ha.2
      obtain ⟨x,hx,hy⟩:=Finset.not_disjoint_iff.mp hd
      exact (Relation.ReflTransGen.single ⟨x,hx,hy⟩).trans ih
  · intro h
    induction h with
    | refl=>exact SimpleGraph.Reachable.refl _
    | tail h hstep ih=>
      obtain ⟨x,hx,hy⟩:=hstep
      exact ih.trans (actualProjectedSharedRead_join N M L cut Read _ _ x hx hy)

variable (π:V→V')(hSurj:Function.Surjective π)
variable (hSupport:∀i,s i=t(π i))
variable (hDuplicate:∀i j:V,π i=π j→i≠j→(t(π i)).Nonempty)

theorem actualOldRatioSelectedProjectedQuotientReach432(i j:V):
    (actualProjectedDecoratedComponents N M L cut Read).Reachable i j↔
      (actualProjectedDecoratedComponents N M L cut Read').Reachable (π i) (π j):=
  (actualOldRatioSelectedProjectedReachIff432 L cut Read i j).trans
    ((actualOldPhysicalOverlapQuotientReachIff432 π s t hSupport hSurj hDuplicate i j).trans
      (actualOldRatioSelectedProjectedReachIff432 L cut Read' (π i) (π j)).symm)

variable [Fintype V][DecidableEq V][Fintype V'][DecidableEq V']

/-- Exact full actual projected component support under
same-support quotient, retaining all original actual
unions. This equality, and not a post-hoc new support
cover, is the geometry source for a common physical
component charge. -/
theorem actualOldRatioSelectedProjectedQuotientSupport432(u:V):
    ((Finset.univ.filter fun v=>(actualProjectedDecoratedComponents N M L cut Read).Reachable u v).biUnion s)=
      ((Finset.univ.filter fun v=>(actualProjectedDecoratedComponents N M L cut Read').Reachable (π u) v).biUnion t):=by
  classical
  simp_rw [actualOldRatioSelectedProjectedReachIff432 L cut Read]
  simp_rw [actualOldRatioSelectedProjectedReachIff432 L cut Read']
  exact actualOldPhysicalOverlapQuotientSupportEq432 π s t hSupport hSurj hDuplicate u

end
end Step17Source.Occupied.Marked
