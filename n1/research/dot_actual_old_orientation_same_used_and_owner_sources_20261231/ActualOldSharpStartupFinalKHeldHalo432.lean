import ActualOldSharpSeedFaceHeldMask432
import ActualOldStartupOwnerExactIdentification432

/-! Literal old Startup §1 held 5b halo for one actual
final merged K. Every potential face contributing the external
sharp factor already belongs to that held raw roster.
No new physical derivative or mask. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualNativeH2OwnerJoin851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

/-- The original Startup derivative holds links meeting the
5b-neighborhood of the actual assigned flags. Endpoint
distance is the literal same native periodic sup metric. -/
def actualOldSharpStartupFinalKHeldHalo432(b:ℕ)(i:K):Finset (Link n):=
  Finset.univ.filter fun e=>∃f∈actualOldFinalKMergedFlags432 D R i,
    nativeSupDist (toNativeSite f.val) (toNativeSite e.1)≤5*b ∨
    nativeSupDist (toNativeSite f.val) (toNativeSite (advance e.1 e.2))≤5*b

theorem actualOldSharpStartupFinalKReadSubsetHeldHalo432
    (b:ℕ)(hb:1≤b)(i:K):
    actualOldSharpFinalKCompleteFaceReads432 D R i⊆
      actualOldSharpStartupFinalKHeldHalo432 D R b i:=by
  intro e he
  obtain ⟨p,hp,he⟩:=Finset.mem_biUnion.mp he
  have he':e∈actualOldPlaquetteRead p:=List.mem_toFinset.mp he
  obtain ⟨B,hB,hpB⟩:=(actualOldMergedKCollarMem432 D _ p).mp hp
  obtain ⟨htouch,hOwn⟩:=(actualOldOwnedCollarRoster_mem432 D B p).mp hpB
  obtain ⟨x,hx⟩:=Finset.not_disjoint_iff_nonempty_inter.mp htouch.2
  obtain ⟨hxF,hxP⟩:=Finset.mem_inter.mp hx
  let f:D.flags:=⟨x,hxF⟩
  have hOwner:D.owner432 p htouch∈R.members i:=
    (actualOldMergedKCollarOwned432 D _ p htouch).mp hp
  have eqOwner:=D.ownerContainsTouchedFlag432 p htouch f hxP
  have hf:f∈actualOldFinalKMergedFlags432 D R i:=by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eqOwner ▸ hOwner⟩
  have hc1:=actualOldPlaquetteCornerDistance432 p x hxP
  have hc2:=actualOldPlaquetteCornerDistance432 p e.1
    (actualOldSharpFaceStoredBaseCorner432 p e he')
  have htri:=nativeSupTriangle (toNativeSite x) (toNativeSite p.1) (toNativeSite e.1)
  rw [nativeSupSymm (toNativeSite x) (toNativeSite p.1)] at htri
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,f,hf,Or.inl ?_⟩
  change nativeSupDist (toNativeSite x) (toNativeSite e.1)≤5*b
  omega

/-- Any original Startup good-link variation keeps the
actual original halo fixed, hence leaves the whole true
external complex marker factor and all its marked factors
constant, not merely differentiable almost everywhere.
The underlying whole K source and original guards remain
those of the selected Startup branch. -/
theorem actualOldSharpStartupFinalKMarkerHeld432
    (b:ℕ)(hb:1≤b)(η:ℝ)(z:ℂ)(U V:Config n)(i:K)
    (h:∀e∈actualOldSharpStartupFinalKHeldHalo432 D R b i,U e=V e):
    actualOldSharpComplexFinalKScalar432 D R η z U i=
      actualOldSharpComplexFinalKScalar432 D R η z V i ∧
    ∀p:OldPlaquetteIndex n,
      actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p=
      actualOldSharpComplexFinalKMarkedScalar432 D R η z V i p:=
  actualOldSharpFinalKComplexHeldReadEq432 D R η z U V i _
    (actualOldSharpStartupFinalKReadSubsetHeldHalo432 D R b hb i) h

end
end Step17Source.Occupied.Marked
