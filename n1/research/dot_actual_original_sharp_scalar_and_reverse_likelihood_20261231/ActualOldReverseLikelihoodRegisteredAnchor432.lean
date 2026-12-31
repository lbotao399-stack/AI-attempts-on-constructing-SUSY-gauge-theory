import ActualOldReverseLikelihoodOwnerRoster432

namespace XuGap
open scoped BigOperators
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
  ActualGeneratedAncillaryQueryCounts851 ActualSeedOwnerCardinality851 NativeSchwartz
noncomputable section
variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m


/-- If the original registered H1 location convention uses
an indicated subset of the true incident endpoints, keep
that exact location roster. Do not enlarge the actual
retained likelihood support simply to apply a price. The
same true geographic count/diameter proofs restrict to it. -/
theorem actualOldReverseLikelihoodRegisteredAnchorCount432
    {Seed:Type*}[Fintype Seed](sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)(b Ninc:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤Ninc)
    (anchors:ActualOldReverseLikelihoodKey432 m→Finset (NativeSite m))
    (hAnch:∀l,anchors l⊆actualOldReverseLikelihoodAnchors432 l):
    (generatedLikelihoodRows sites r C0 anchors).card≤
      5*(Ninc*(2*b+1)^4*nativeOwnerCount sites r C0):=
  actualGeneratedTagCount sites r (by linarith) C0 b Ninc hb hi anchors
    (fun l x hx=>actualOldReverseLikelihoodRepresentativeBound432 r hr l x (hAnch l hx))

theorem actualOldReverseLikelihoodRegisteredAnchorDiam432(r:ℝ)(hr:1≤r)
    (anchors:ActualOldReverseLikelihoodKey432 m→Finset (NativeSite m))
    (hAnch:∀l,anchors l⊆actualOldReverseLikelihoodAnchors432 l)
    (l:ActualOldReverseLikelihoodKey432 m)(x:NativeSite m)(hx:x∈anchors l)
    (y:NativeSite m)(hy:y∈anchors l):dist x y≤8*r:=
  actualOldReverseLikelihoodAnchorDiam432 r hr l x (hAnch l hx) y (hAnch l hy)

end
end XuGap
