import ActualOldRatioPhysicalOverlapQuotient432
import OriginalActualOrdinaryProjectedComponentWindow851

/-! Direct actual ordinary projected overlap graph source
from immutable OriginalActualOrdinaryProjectedComponentWindow851
blob c3e5606ada6de148d95a1ae0b023092fd6d62496.
The selected scalar ratio-block quotient is legitimate
ONLY with the same complete projected original support
at each true occurrence and nonempty duplicate fibers.
The same physical component and its actual coordinate
support are unchanged. Native source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {V V' C:Type}
variable (D:V→ActualOrdinaryDecoratedRead n m)
variable (D':V'→ActualOrdinaryDecoratedRead n m)(L:ℕ)
local notation "s"=>fun v=>ordinaryOutputCompleteSupport L (D v)
local notation "t"=>fun v=>ordinaryOutputCompleteSupport L (D' v)

/-- Original actual ordinary graph edge is a literal shared
output physical site; reflexivity is allowed even if support
is empty. No changed support at graph construction. -/
theorem actualOldOriginalOrdinaryOverlapReachIff432(i j:V):
    (actualOrdinaryProjectedComponents D L).Reachable i j↔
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
      exact ih.trans (actualOrdinarySharedOutputRead_join D L _ _ x hx hy)

variable (π:V→V')(hSurj:Function.Surjective π)
variable (hSupport:∀i,s i=t(π i))
variable (hDuplicate:∀i j:V,π i=π j→i≠j→(t(π i)).Nonempty)

/-- Exact actual original component reach relation after
contracting the selected ratio support-identical fibers.
Can keep all other physical roles singleton, including
empty-support scalar units. -/
theorem actualOldOriginalOrdinaryRatioQuotientReach432(i j:V):
    (actualOrdinaryProjectedComponents D L).Reachable i j↔
      (actualOrdinaryProjectedComponents D' L).Reachable (π i) (π j):=
  (actualOldOriginalOrdinaryOverlapReachIff432 D L i j).trans
    ((actualOldPhysicalOverlapQuotientReachIff432 π s t hSupport hSurj hDuplicate i j).trans
      (actualOldOriginalOrdinaryOverlapReachIff432 D' L (π i) (π j)).symm)

/-- Original same physical full coordinate support, by the
literal original component index maps and the actual
projected support. Does not assert numerical Gamma values. -/
variable (p:V→C)(p':V'→C)(hp:∀i,p'(π i)=p i)
theorem actualOldOriginalOrdinaryRatioCoordinateSupport432(c:C):
    actualOrdinaryComponentCoordinateSupport D L p c=
      actualOrdinaryComponentCoordinateSupport D' L p' c:=by
  classical
  ext g
  unfold actualOrdinaryComponentCoordinateSupport
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,hu,hRead⟩
    exact ⟨π u,by simpa [hp] using hu,by simpa [←hSupport] using hRead⟩
  · rintro ⟨u,hu,hRead⟩
    obtain ⟨v,hv⟩:=hSurj u
    refine ⟨v,?_,?_⟩
    · simpa [←hp,hv] using hu
    · simpa [hSupport,hv] using hRead

end
end Step17Source.Occupied.Marked
