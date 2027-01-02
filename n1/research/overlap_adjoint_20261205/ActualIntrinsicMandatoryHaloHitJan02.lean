import ActualCorrectedOwnerBoundaryReplayJan02
import ActualCorrectedRegionGuardPacketJan02

/-! Necessary outsider exclusion for the actual original component.
A selected raw seed whose true mandatory H500 support hits X is
in the same actual component, independently of current coefficient,
numbered roles, and other negative query sites. This condition alone
does not replace the complete mandatory identity-word footprint. -/
namespace XuGap.ActualCorrectedOwnerBoundaryReplayJan02
noncomputable section
variable {S:Type}[Fintype S][DecidableEq S]
variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
open ActualGeneratedSeedGeometry851
variable (sites:S→Finset (NativeSite m))(r:ℝ)

def actualIntrinsicMandatoryHaloHitQueryJan02(X:Finset (NativeSite m)):Finset S:=by
  classical
  exact Finset.univ.filter (fun s=>¬Disjoint (originalFullSeedHalo851 sites r s) X)

theorem actualIntrinsicMandatoryHaloHitQueryMemJan02
    (X:Finset (NativeSite m))(s:S):
    s∈actualIntrinsicMandatoryHaloHitQueryJan02 sites r X↔
    ∃x∈originalFullSeedHalo851 sites r s,x∈X:=by
  classical
  simp only [actualIntrinsicMandatoryHaloHitQueryJan02,Finset.mem_filter,
    Finset.mem_univ,true_and,Finset.disjoint_left]
  push_neg
  rfl

/-- Owner-boundary guard metadata itself is a union over the true
raw seeds, so its non-overlap query can also be generated as a
finite per-seed hit test. No traversal of an outside component is
required for this part of the identity-word footprint. -/
theorem actualOwnerBoundaryQueryUnionJan02(adj:S→S→Prop)(C:Finset S):
    actualOwnerBoundaryQueryJan02 adj C=
      C.biUnion (fun s=>actualOwnerBoundaryQueryJan02 adj {s}):=by
  classical
  ext y
  unfold actualOwnerBoundaryQueryJan02
  simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_biUnion,Finset.mem_singleton]
  constructor
  · rintro (hy|⟨s,hs,hy⟩)
    · exact ⟨y,hy,Or.inl rfl⟩
    · exact ⟨s,hs,Or.inr hy⟩
  · rintro ⟨s,hs,hy|hy⟩
    · exact Or.inl (hy ▸ hs)
    · exact Or.inr ⟨s,hs,hy⟩

end
end XuGap.ActualCorrectedOwnerBoundaryReplayJan02
