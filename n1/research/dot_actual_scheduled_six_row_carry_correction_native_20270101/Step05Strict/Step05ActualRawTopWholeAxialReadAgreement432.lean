import Step05ActualRawTopGeneratedTagReads432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
variable {n:ℕ}[NeZero n]

theorem rawTopCanonicalSquareByCurvature432(U:Config n)(o:Site n)(f:RawTopCanonicalSquareTag432):
    rawTopCanonicalSquareValue432 U o (some f)=
      if f.positive then rawTopPathCurvatureGroup432 U o f.arg else
        (rawTopPathCurvatureGroup432 U o f.arg)⁻¹:=by
  unfold rawTopCanonicalSquareValue432 rawTopPathCurvatureGroup432 RawTopCanonicalSquareTag432.arg
  dsimp
  split <;> group

/-- Same exact generated ordered canonical positive group
factor product, whenever all its genuine lifted proof-only
stored links agree. None is the exact degenerate identity. -/
theorem rawTopSameLiftGeneratedReadEq432(U V:Config n)(o:Site n)(p q:List Step)
    (h:SameLift p q)
    (hr:∀e∈(rawTopGeneratedTagLiftedReads432 p q h).image (rawTopStoredPhysical432 o),U e=V e):
    signedTransport U o p*(signedTransport U o q)⁻¹=
      signedTransport V o p*(signedTransport V o q)⁻¹:=by
  rw [←rawTopSameLiftFactorProduct432 U o p q h,
    ←rawTopSameLiftFactorProduct432 V o p q h]
  congr 1
  apply List.map_congr_left
  intro f hf
  cases f with
  | none=>rfl
  | some f=>
    rw [rawTopCanonicalSquareByCurvature432,rawTopCanonicalSquareByCurvature432,
      rawTopGeneratedTagCurvatureReadEq432 U V o p q h f hf hr]

/-- Complete geometric proof-fill roster for all original
axial numerical stored reads in the actual first common
lift. E's own numeric/negative/guard roster remains in
the original graph; this only adds generated square reads. -/
def rawTopWholeAxialProofFill432{origin:Site n}{reads:Finset (Link n)}
    (R:ActualRawTopAxialReadRoster432 origin reads):Finset RawTopLiftedStored432:=by
  classical
  exact reads.attach.biUnion fun e=>rawTopGeneratedTagLiftedReads432
      (R.nodeRoute e.val.1++[.inl e.val.2])
      (R.nodeRoute (advance e.val.1 e.val.2)) (R.sameLift e.val e.property)

theorem rawTopWholeAxialProofFillReadEq432(U V:Config n)
    {origin:Site n}{reads:Finset (Link n)}(R:ActualRawTopAxialReadRoster432 origin reads)
    (he:∀e∈(rawTopWholeAxialProofFill432 R).image (rawTopStoredPhysical432 origin),U e=V e)
    (e:Link n)(h:e∈reads):
    signedTransport U origin (R.nodeRoute e.1)*U e*
      (signedTransport U origin (R.nodeRoute (advance e.1 e.2)))⁻¹=
    signedTransport V origin (R.nodeRoute e.1)*V e*
      (signedTransport V origin (R.nodeRoute (advance e.1 e.2)))⁻¹:=by
  let p:=R.nodeRoute e.1++[Sum.inl e.2]
  let q:=R.nodeRoute (advance e.1 e.2)
  have hp:=rawTopSameLiftGeneratedReadEq432 U V origin p q (R.sameLift e h) (by
    intro a ha
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ha
    apply he
    refine Finset.mem_image.mpr ⟨v,?_,rfl⟩
    unfold rawTopWholeAxialProofFill432
    exact Finset.mem_biUnion.mpr ⟨⟨e,h⟩,Finset.mem_attach _ _,hv⟩)
  dsimp [p,q] at hp
  simp [signedTransport_append,signedTransport,stepUnit,R.baseEnd e h,mul_assoc] at hp ⊢
  exact hp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopSameLiftGeneratedReadEq432
#print axioms Step17Source.Occupied.Marked.rawTopWholeAxialProofFillReadEq432
