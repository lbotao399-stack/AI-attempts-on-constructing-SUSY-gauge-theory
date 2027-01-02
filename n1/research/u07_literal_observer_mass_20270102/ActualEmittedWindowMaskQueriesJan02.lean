import ActualEmittedWindowClosureJan02
import ActualCReversePhysicalSeedQueriesJan02
import ActualCPhysicalForestTagQueriesJan02
import ActualOldIncomingRawFlagBadMeasurable432

/-! Complete positive and negative mask/seed/tree query closure
of the actual Used own-window numerical source. Query roles
are structural; only literal Bad(V) face tests append held raw
coarse arguments. No inactive coordinate becomes an active z.
Source-only, original coimport pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851
noncomputable section
variable {N M:ℕ+}{I J Seed:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(w:Windows J (Link N.val×Fin 3))
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
local notation "Y"=>NativeSite M.val

/-- Use the original full possible row incidence, NOT merely
the currently nonzero or selected affine rows. This retains
negative selection answers and all originally inactive
columns of the required own-window matrix. -/
def actualEmittedWindowMaskLinksJan02
    (raw:Finset (Link N.val))(zs:Finset J):Finset (Link N.val):=by
  classical
  let U:=actualOldUsedColorSaturated432 w raw zs
  let Q:=U.biUnion (fun i=>actualOldAffineColumnWindowRoster432 w (w.loc i))
  let P:Finset Row:=Finset.univ.filter fun a=>
    ∃q∈Q,q.1∈actualOldAffinePotentialPhysical432 T R a
  exact raw∪(Q.image Prod.fst)∪P.biUnion (actualOldAffinePotentialPhysical432 T R)

/-- Exact original endpoint-nearness neighborhood for the
frozen/active predicate; do not add a numerical fine read for
each site in this query. -/
def actualEmittedMaskLinkBallJan02(r:ℝ)(e:Link N.val):Finset Y:=by
  classical
  exact Finset.univ.filter fun y=>
    dist (nativeCenteredParent (m:=M.val) step.L e.1) y≤10*r ∨
    dist (nativeCenteredParent (m:=M.val) step.L (advance e.1 e.2)) y≤10*r

def actualEmittedWindowMaskBallJan02
    (r:ℝ)(raw:Finset (Link N.val))(zs:Finset J):Finset Y:=
  (actualEmittedWindowMaskLinksJan02 T R w raw zs).biUnion
    (actualEmittedMaskLinkBallJan02 (step:=step) r)

variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (r:ℝ)(raw:Finset (Link N.val))(zs:Finset J)
local notation "Query"=>actualEmittedWindowMaskBallJan02 T R w r raw zs
local notation "Links"=>actualEmittedWindowMaskLinksJan02 T R w raw zs

/-- All possible original typed seed labels, including absent
fine/noise choices and all true local candidate Bad labels.
This is NOT a product of numerical raw U factors. -/
def actualEmittedWindowMaskSeedsJan02:=
  actualCReverseSeedLabels X step.L (id:Y→Y) Query

def actualEmittedWindowMaskTagsJan02:Finset (Site M.val):=
  actualCPhysicalTreeTagReads (M:=M) step Links

def actualEmittedWindowMaskSupportJan02:Finset Y:=
  Query∪(actualEmittedWindowMaskSeedsJan02 T R w X r raw zs).biUnion
    (actualCorrectedPossibleSeedSitesJan02 X step.L (id:Y→Y))∪
  (actualEmittedWindowMaskTagsJan02 T R w raw zs).image toNativeSite

/-- Only true coarse Bad(V) tests introduce additional numeric
held dependencies here. Negative fine/noise bits are already
in the original discrete label law, not extra Gaussian reads. -/
def actualEmittedWindowMaskPacketJan02:Packet:=
  {held:=Query.biUnion fun y=>actualOldIncomingFlagCompleteReads432 (fromNativeSite y)}

theorem actualEmittedWindowMaskPacketNoZJan02:
    (actualEmittedWindowMaskPacketJan02 T R w r raw zs).z=∅:=rfl

theorem actualEmittedWindowMaskPacketNoRawJan02:
    (actualEmittedWindowMaskPacketJan02 T R w r raw zs).raw=∅:=rfl

/-- Exact logical locality of the original frozen-site mask
on a fixed actual link set. Hold all original tree answers,
and the selected memberships of every positively OR
negatively queried possible original seed label. -/
theorem actualEmittedMaskFrozenLocalJan02
    (Sf Sf':Finset (RegisteredFace N.val))(Sn Sn':Finset (RegisteredBond M.val))
    (Bad Bad':Finset Y)(tree tree':Link N.val→Bool)
    (e:Link N.val)(he:e∈Links)
    (hTree:tree e=tree' e)
    (hSeed:∀s∈actualEmittedWindowMaskSeedsJan02 T R w X r raw zs,
      s∈actualChosenSeeds Sf Sn Bad↔s∈actualChosenSeeds Sf' Sn' Bad'):
    actualFrozenLink (generatedSeedSites X step.L (id:Y→Y) Sf Sn Bad) step.L r tree e=
      actualFrozenLink (generatedSeedSites X step.L (id:Y→Y) Sf' Sn' Bad') step.L r tree' e:=by
  classical
  let P:=actualEmittedMaskLinkBallJan02 (step:=step) r e
  have hP:P⊆Query:=by
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨e,he,hy⟩
  have hTest (a:RegisteredFace N.val⊕(RegisteredBond M.val⊕Y))
      (ha:a∈actualCReverseSeedLabels X step.L (id:Y→Y) P):
      a∈actualChosenSeeds Sf Sn Bad↔a∈actualChosenSeeds Sf' Sn' Bad':=
    hSeed a (actualCReverseSeedLabels_mono X step.L (id:Y→Y) hP ha)
  have hx (S0:Finset (RegisteredFace N.val))(N0:Finset (RegisteredBond M.val))(B0:Finset Y):
      (∃s:actualChosenSeeds S0 N0 B0,∃y∈generatedSeedSites X step.L (id:Y→Y) S0 N0 B0 s,
        dist (nativeCenteredParent (m:=M.val) step.L e.1) y≤10*r ∨
          dist (nativeCenteredParent (m:=M.val) step.L (advance e.1 e.2)) y≤10*r) ↔
      ∃a∈actualCReverseSeedLabels X step.L (id:Y→Y) P,a∈actualChosenSeeds S0 N0 B0:=by
    constructor
    · rintro ⟨s,y,hy,hd⟩
      refine ⟨s.val,?_,s.property⟩
      apply (actualCReverseSeedLabels_mem X step.L (id:Y→Y) P s.val).mpr
      exact ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
    · rintro ⟨a,ha,hs⟩
      obtain ⟨y,hy,hP⟩:=(actualCReverseSeedLabels_mem X step.L (id:Y→Y) P a).mp ha
      exact ⟨⟨a,hs⟩,y,hy,(Finset.mem_filter.mp hP).2⟩
  have hbool:actualFrozenLink (generatedSeedSites X step.L (id:Y→Y) Sf Sn Bad) step.L r tree e=true↔
      actualFrozenLink (generatedSeedSites X step.L (id:Y→Y) Sf' Sn' Bad') step.L r tree' e=true:=by
    simp only [actualFrozenLink,decide_eq_true_eq,hTree,hx]
    constructor
    · rintro ⟨ht,a,ha,hs⟩
      exact ⟨ht,a,ha,(hTest a ha).mp hs⟩
    · rintro ⟨ht,a,ha,hs⟩
      exact ⟨ht,a,ha,(hTest a ha).mpr hs⟩
  cases ha:actualFrozenLink (generatedSeedSites X step.L (id:Y→Y) Sf Sn Bad) step.L r tree e <;>
    cases hb:actualFrozenLink (generatedSeedSites X step.L (id:Y→Y) Sf' Sn' Bad') step.L r tree' e <;> simp_all

end
end Step17Source.Occupied.Marked
