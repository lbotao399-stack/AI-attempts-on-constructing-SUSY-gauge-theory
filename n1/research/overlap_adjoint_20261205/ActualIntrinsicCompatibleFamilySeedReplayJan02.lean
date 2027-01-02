import ActualIntrinsicMandatoryIdentityFootprintJan02
import ActualIntrinsicOptionalNearQueryJan02

/-! Reverse local-to-global seed assembly on the actual
physical identity footprint. Compatible local components use
disjoint *exact final X*, not arbitrary cover rectangles.
Every locally owned raw seed retains its genuine mandatory
identity footprint. Thus a selected seed in another member's
true join/hit/near query is impossible, with no new sampling
of expansion sectors and no requirement to exclude unrelated
positive nearby sites outside the actual exact footprint. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Label:Type}[DecidableEq Label]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(r:ℝ)
local notation "sites"=>actualCorrectedPossibleSeedSitesJan02 Xseed L (id:Y→Y)
local notation "Foot"=>actualIntrinsicMandatorySeedIdentityFootprintJan02 Xseed L r
local notation "Hit"=>actualIntrinsicMandatoryIdentityHitQueryJan02 Xseed L r

/-- Every genuine incident site is in the original H500
identity footprint of its actual raw seed. -/
theorem actualIntrinsicSeedIncidentInFootprintJan02(hr:0≤r)(s:RawSeed)(x:Y)
    (hx:x∈sites s):x∈Foot s:=by
  apply Finset.mem_union_left
  unfold originalFullSeedHalo851
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,by rw [dist_self]; positivity⟩

/-- Literal optional H200/H300/H304 negative query is in
the fixed physical hit query whenever its actual anchor
lies inside the true component X. Radius≤500 is the
actual original mandatory kind table, not a geometric
enlargement of the optional numerical support. -/
theorem actualIntrinsicOptionalNearSubsetHitJan02(hr:0≤r)
    (k:OriginalShortMandatoryKind851)(hk:k.radius≤500)
    (anchors support:Finset Y)(hA:anchors⊆support):
    actualIntrinsicOptionalNearSeedLabelsJan02 Xseed L r k anchors⊆Hit support:=by
  intro s hs
  obtain ⟨x,hx,y,hy,hxy⟩:=(actualIntrinsicOptionalNearSeedMemJan02 Xseed L r k anchors s).mp hs
  apply (actualIntrinsicMandatoryIdentityHitQueryMemJan02 Xseed L r support s).mpr
  refine ⟨x,Finset.mem_union_left _ ?_,hA hx⟩
  unfold originalFullSeedHalo851
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,?_⟩
  exact hxy.trans (mul_le_mul_of_nonneg_right hk hr)

/-- A literal registered joining query with a true incident
site in the local actual support is also an exact identity
hit; this consumes the original typed query site inclusion,
never reverse-maps an arbitrary raw numerical roster. -/
theorem actualIntrinsicJoinQuerySubsetHitJan02(hr:0≤r)(query:Finset RawSeed)(support:Finset Y)
    (hJoin:∀s∈query,∃x∈sites s,x∈support):
    query⊆Hit support:=by
  intro s hs
  obtain ⟨x,hx,hy⟩:=hJoin s hs
  exact (actualIntrinsicMandatoryIdentityHitQueryMemJan02 Xseed L r support s).mpr
    ⟨x,actualIntrinsicSeedIncidentInFootprintJan02 Xseed L r hr s x hx,hy⟩

variable (family:Finset Label)(own:Label→Finset RawSeed)(support:Label→Finset Y)

/-- Original primary sector determined by the actual full
compatible component family (the separate Bad coverage
receipt identifies its flag summand with actual Bad(V)).
The fine/noise summands are expansion labels, not
independent auxiliary probabilities. -/
def actualIntrinsicFamilyOwnUnionJan02:Finset RawSeed:=
  family.biUnion own

theorem actualIntrinsicCompatibleFamilyHitExactJan02
    (hSep:∀i∈family,∀j∈family,i≠j→Disjoint (support i) (support j))
    (hFoot:∀i∈family,∀s∈own i,Foot s⊆support i)
    (i:Label)(hi:i∈family):
    actualIntrinsicFamilyOwnUnionJan02 family own∩Hit (support i)=
      own i∩Hit (support i):=by
  classical
  ext s
  simp only [Finset.mem_inter,actualIntrinsicFamilyOwnUnionJan02,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j,hj,hs⟩,hh⟩
    by_cases e:j=i
    · exact ⟨e ▸ hs,hh⟩
    · obtain ⟨x,hx,hy⟩:=(actualIntrinsicMandatoryIdentityHitQueryMemJan02 Xseed L r (support i) s).mp hh
      exact False.elim ((Finset.disjoint_left.mp (hSep j hj i hi e)) (hFoot j hj s hs hx) hy)
  · rintro ⟨hs,hh⟩
    exact ⟨⟨i,hi,hs⟩,hh⟩

/-- Exact restriction of any of the *actual* join queries to
the same full compatible family's sector. The proof first
uses hit equality (no globally witnessed image). -/
theorem actualIntrinsicCompatibleFamilyJoinExactJan02
    (hSep:∀i∈family,∀j∈family,i≠j→Disjoint (support i) (support j))
    (hFoot:∀i∈family,∀s∈own i,Foot s⊆support i)
    (i:Label)(hi:i∈family)(query:Finset RawSeed)(hQ:query⊆Hit (support i)):
    actualIntrinsicFamilyOwnUnionJan02 family own∩query=own i∩query:=by
  classical
  have h:=actualIntrinsicCompatibleFamilyHitExactJan02 Xseed L r family own support hSep hFoot i hi
  ext s
  constructor
  · intro hs
    obtain ⟨hu,hq⟩:=Finset.mem_inter.mp hs
    have hh:=Finset.mem_inter.mp
      (h ▸ Finset.mem_inter.mpr ⟨hu,hQ hq⟩)
    exact Finset.mem_inter.mpr ⟨hh.1,hq⟩
  · intro hs
    obtain ⟨ho,hq⟩:=Finset.mem_inter.mp hs
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,ho⟩,hq⟩

/-- Near queries are negative on the canonical local sector
by original optional eligibility. Equality of the restriction
on this exact genuine query then makes them negative in the
assembled primary sector as well. No independent observer bit. -/
theorem actualIntrinsicCompatibleFamilyNearExactJan02
    (hSep:∀i∈family,∀j∈family,i≠j→Disjoint (support i) (support j))
    (hFoot:∀i∈family,∀s∈own i,Foot s⊆support i)
    (i:Label)(hi:i∈family)(near:Finset RawSeed)(hQ:near⊆Hit (support i))
    (hNeg:own i∩near=∅):
    actualIntrinsicFamilyOwnUnionJan02 family own∩near=∅:=
  (actualIntrinsicCompatibleFamilyJoinExactJan02 Xseed L r family own support hSep hFoot i hi near hQ).trans hNeg

end
end Step17Source.Occupied.Marked
