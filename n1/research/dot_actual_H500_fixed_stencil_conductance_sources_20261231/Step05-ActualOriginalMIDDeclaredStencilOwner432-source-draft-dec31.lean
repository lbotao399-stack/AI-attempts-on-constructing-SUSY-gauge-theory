import Step05ActualAssignedMIDOwnerConductance432
import OriginalActualFullIncidentMatchingIntegrated851

/-! Original assigned stencils: retain the actual finite potential-update
roster (including accidental numerical equality). A link shared by two
declared stencils belongs to one original H500 connected seed owner.
No numerical definition of C or fresh repair selection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.NativeSchwartz
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualOriginalMIDDeclaredStencilUnion432 {Seed:Type*}
    (S:Finset Seed)(stencil:Seed→Finset (ActualMidStoredLink432 N)):
    Finset (ActualMidStoredLink432 N):=by
  classical
  exact S.biUnion stencil

theorem actualOriginalMIDStencilOwnerCover432 {Seed:Type*}
    (L:ℕ)(cutN:Paper.Lattice N)(sites:Seed→Finset (NativeSite M.val))
    (b:ℕ)(S:Finset Seed)(stencil:Seed→Finset (ActualMidStoredLink432 N))
    (hStencil:∀s∈S,∀e∈stencil s,
      actualOwnerMIDRootProjection432 (M:=M) L cutN e∈originalFullSeedHalo851 sites (b:ℝ) s):
    ∀e∈actualOriginalMIDDeclaredStencilUnion432 S stencil,
      actualOwnerMIDRootProjection432 (M:=M) L cutN e∈
        S.biUnion (originalFullSeedHalo851 sites (b:ℝ)):=by
  classical
  intro e he
  obtain ⟨s,hs,hse⟩:=Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨s,hs,hStencil s hs e hse⟩

theorem actualOriginalH500HaloSharedOwner432 {Seed:Type*}[Fintype Seed]
    (sites:Seed→Finset (NativeSite M.val))(b:ℕ)(s t:Seed)
    (x:NativeSite M.val)
    (hs:x∈originalFullSeedHalo851 sites (b:ℝ) s)
    (ht:x∈originalFullSeedHalo851 sites (b:ℝ) t):
    originalFullSeedOwner851 sites (b:ℝ) s=originalFullSeedOwner851 sites (b:ℝ) t:=by
  classical
  by_cases h:s=t
  · rw [h]
  apply SimpleGraph.ConnectedComponent.eq.mpr
  have ha:(XuGap.mixedPackingGraph944 (originalFullSeedHalo851 sites (b:ℝ))).Adj s t:=
    ⟨h,fun hd=>(Finset.disjoint_left.mp hd) hs ht⟩
  exact ha.reachable

/-- When every incident link/face endpoint projected from an actual
declared stencil has the strict H500 margin, the same common endpoint
witness establishes equal original seed owners across the adjacency.
It is not inferred merely from numerical support. -/
theorem actualOriginalMIDStencilSharedProjectedOwner432 {Seed:Type*}[Fintype Seed]
    (sites:Seed→Finset (NativeSite M.val))(b:ℕ)
    (stencil:Seed→Finset (ActualMidStoredLink432 N))
    (projectedAnchor:ActualMidStoredLink432 N→Finset (NativeSite M.val))
    (hAll:∀s e,e∈stencil s→projectedAnchor e⊆originalFullSeedHalo851 sites (b:ℝ) s)
    (s t:Seed)(e f:ActualMidStoredLink432 N)(he:e∈stencil s)(hf:f∈stencil t)
    (x:NativeSite M.val)(hx:x∈projectedAnchor e)(hy:x∈projectedAnchor f):
    originalFullSeedOwner851 sites (b:ℝ) s=originalFullSeedOwner851 sites (b:ℝ) t:=
  actualOriginalH500HaloSharedOwner432 sites b s t x (hAll s e he hx) (hAll t f hf hy)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalMIDStencilSharedProjectedOwner432
