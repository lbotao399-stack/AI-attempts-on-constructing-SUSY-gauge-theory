import XuGap.ActualU03SeedComponentOwner948

/-! Freeze10r of primary §10.3, using BOTH physical fine link
endpoints and true original centered parent. Potential-row selection
is prior to numerical coefficients. All selected rows depend on
complete seed membership tests on this fixed potential roster. -/
namespace XuGap.ActualU03LiteralFreezeSelection948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948 XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualU03TypedSeedRoster948 XuGap.ActualU03SeedComponentOwner948
open XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualFiniteSU2OverlapU01 (Link advance)
variable {L n:ℕ} [NeZero n] [NeZero (L*n)]
noncomputable section

def fineEndpoints (e:Link (L*n)):Finset (Site n):=
  {physicalCell (L:=L) (n:=n) (originalSite e.1),
    physicalCell (L:=L) (n:=n) (originalSite (advance e.1 e.2))}

def frozen (b:ℕ)(S:Finset (TypedSeed L n))(nt:Finset (Link (L*n)))(e:Link (L*n)):Prop:=
  e∈nt ∧ ∃ a∈S,¬Disjoint (fineEndpoints (L:=L) (n:=n) e) (padded (10*b) (seedSites a))

def active (b:ℕ)(S:Finset (TypedSeed L n))(nt:Finset (Link (L*n)))(e:Link (L*n)):Prop:=
  e∈nt ∧ ¬frozen b S nt e

def rowSelected (b:ℕ)(S:Finset (TypedSeed L n))(nt P:Finset (Link (L*n))):Prop:=
  ∃ e∈P,active b S nt e

theorem actual_frozen_has_owner (b:ℕ)(S:Finset (TypedSeed L n))(nt:Finset (Link (L*n)))
    (e:Link (L*n))(h:frozen b S nt e):
    ∃ a∈S,¬Disjoint (fineEndpoints (L:=L) (n:=n) e)
          (ownerSupport b (seedComponent b S a)):=by
  classical
  obtain ⟨_,a,ha,h⟩:=h
  refine ⟨a,ha,?_⟩
  intro hd
  apply h
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hy':x∈({a}:Finset (TypedSeed L n)).biUnion (fun c=>padded (10*b) (seedSites c)):=
    Finset.mem_biUnion.mpr ⟨a,by simp,hy⟩
  have hz:=actual_required_region_subset b (10*b) {a} (by omega) hy'
  obtain ⟨a',ha',hz'⟩:=Finset.mem_biUnion.mp hz
  have he:a'=a:=Finset.mem_singleton.mp ha'
  subst a'
  exact Finset.disjoint_left.mp hd hx (actual_owner_contains_seed_halo b S a ha hz')

local instance : DecidableEq (TypedSeed L n) := Classical.decEq _

theorem actual_freeze_change_has_query_owner (b:ℕ)(S T:Finset (TypedSeed L n))
    (nt:Finset (Link (L*n)))(e:Link (L*n))(h:frozen b (S∪T) nt e)
    (hn:¬frozen b S nt e):
    ∃ a∈T,¬Disjoint (fineEndpoints (L:=L) (n:=n) e)
          (ownerSupport b (seedComponent b (S∪T) a)):=by
  classical
  obtain ⟨he,a,ha,hmeet⟩:=h
  have hnS:a∉S:=fun hs=>hn ⟨he,a,hs,hmeet⟩
  have ht:a∈T:=(Finset.mem_union.mp ha).resolve_left hnS
  refine ⟨a,ht,?_⟩
  intro hd
  apply hmeet
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hy':x∈({a}:Finset (TypedSeed L n)).biUnion (fun c=>padded (10*b) (seedSites c)):=
    Finset.mem_biUnion.mpr ⟨a,by simp,hy⟩
  have hz:=actual_required_region_subset b (10*b) {a} (by omega) hy'
  obtain ⟨a',ha',hz'⟩:=Finset.mem_biUnion.mp hz
  have he':a'=a:=Finset.mem_singleton.mp ha'
  subst a'
  exact Finset.disjoint_left.mp hd hx (actual_owner_contains_seed_halo b (S∪T) a ha hz')

theorem actual_row_selection_loss_has_query_owner (b:ℕ)(S T:Finset (TypedSeed L n))
    (nt P:Finset (Link (L*n)))(h:rowSelected b S nt P)
    (hn:¬rowSelected b (S∪T) nt P):
    ∃ e∈P,∃ a∈T,¬Disjoint (fineEndpoints (L:=L) (n:=n) e)
          (ownerSupport b (seedComponent b (S∪T) a)):=by
  classical
  obtain ⟨e,he,hnt,hf⟩:=h
  have hfr:frozen b (S∪T) nt e:=by
    by_contra hf'
    exact hn ⟨e,he,hnt,hf'⟩
  obtain ⟨a,ha,hq⟩:=actual_freeze_change_has_query_owner b S T nt e hfr hf
  exact ⟨e,he,a,ha,hq⟩

end
end XuGap.ActualU03LiteralFreezeSelection948
#print axioms XuGap.ActualU03LiteralFreezeSelection948.actual_frozen_has_owner
#print axioms XuGap.ActualU03LiteralFreezeSelection948.actual_freeze_change_has_query_owner
#print axioms XuGap.ActualU03LiteralFreezeSelection948.actual_row_selection_loss_has_query_owner
