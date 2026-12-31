import B7ActualOldTopWilsonResidualRows432
import B7ActualOldUnmarkedStartupCollar432
import ActualOldStartupMergedKReferenceSource432

/-! Actual old startup compulsory Wilson energy role of
the original final merged K source. True physical signed
face map, actual failed candidate roster (not the row p
as a fake seed), one initial owner and actual final
member selected once. Only compulsoryExponent computed
here; actual attached difference/whole reference Wick and
original selected region labels remain genuine separate
source. Native replay separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- Physical positive face in original native raw coordinates
associated to the actual channel reference face. Shift the
mapped lower corner by every reversed axis, sort the two
mapped positive directions, and use the actual native cut.
The physical group loop itself may be conjugated/reversed;
its true chord is unchanged. -/
def actualOldTopPhysicalFace432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (p:ActualOrdinarySclFace432 N):OldPlaquetteIndex N.val:=
  let μ:=orderedFaceAxis p.2 0
  let ν:=orderedFaceAxis p.2 1
  let i:=h.1 μ
  let j:=h.1 ν
  let center:=cut+1
  let root:=center+actualFirstSignedSite432 h (p.1-center)
  let lower:=root-(if h.2 μ then 0 else Paper.unitStep i)-
    (if h.2 ν then 0 else Paper.unitStep j)
  ((siteEquiv N cut).symm lower,min i j,max i j)

/-- All actual failed finite candidate queries for the
literal channel row. The complete all-candidate read roster
(also successes/negative queries) is retained separately. -/
def actualOldTopFailedQueries432
    (cut:Paper.Lattice N)(U:Config N.val)(h:ActualFirstSignedChannel432)
    (t rsel:ℝ)(p:ActualOrdinarySclFace432 N):Finset (ActualOrdinarySclFace432 N):=
  (actualOrdinarySclSelectorQueries432 t rsel p).filter fun q=>
    t*Real.exp ((actualOrdinarySclFaceDistance432 p q:ℝ)/rsel)<
      actualOrdinarySclFaceChord432 (actualOldTopRawChannelField432 cut U h) q

theorem actualOldTopFailedQueriesNonempty432
    (cut:Paper.Lattice N)(U:Config N.val)(h:ActualFirstSignedChannel432)
    (t rsel:ℝ)(p:ActualOrdinarySclFace432 N)
    (hf:actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p=false):
    (actualOldTopFailedQueries432 cut U h t rsel p).Nonempty:=by
  by_contra! hnone
  have hall:∀q∈actualOrdinarySclSelectorQueries432 t rsel p,
      actualOrdinarySclFaceChord432 (actualOldTopRawChannelField432 cut U h) q≤
        t*Real.exp ((actualOrdinarySclFaceDistance432 p q:ℝ)/rsel):=by
    intro q hq
    by_contra! hh
    exact hnone ⟨q,Finset.mem_filter.mpr ⟨hq,hh⟩⟩
  have ht:actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p=true:=
    (actualOrdinarySclSelectorFinite432 (actualOldTopRawChannelField432 cut U h) t rsel p).mpr hall
  rw [hf] at ht
  contradiction

theorem actualOldTopFailedTouched432
    (U:Config N.val)(t:ℝ)(p:OldPlaquetteIndex N.val)
    (hp:p∈actualOldStartupFailed432 t U):
    actualOldStartupTouched432 (actualOldStartupFlags432 t U) p:=by
  have hpos:=((Finset.mem_filter.mp hp).2).1
  have hc:p.1∈actualOldPlaquetteCorners432 p:=by simp [actualOldPlaquetteCorners432]
  have hf:p.1∈actualOldStartupFlags432 t U:=Finset.mem_biUnion.mpr ⟨p,hp,hc⟩
  exact ⟨hpos,fun hd=>(Finset.disjoint_left.mp hd) hf hc⟩

/-- Actual source receipts for signed physical face chord
reentry and original halo overlap. No free owner selector:
every true failed candidate decodes to a genuine physical
failed plaquette, and all such witnesses have one actual
initial owner. Both are original geometric theorems on the
same generated D. -/
structure ActualOldTopCompulsoryOwnerReceipt432
    (cut:Paper.Lattice N)(U:Config N.val)(t rsel:ℝ)(halo:ℕ) where
  mappedFailed:∀h p q,q∈actualOldTopFailedQueries432 cut U h t rsel p→
    actualOldTopPhysicalFace432 cut h q∈actualOldStartupFailed432 t U
  coherent:∀h p q q'
    (hq:q∈actualOldTopFailedQueries432 cut U h t rsel p)
    (hq':q'∈actualOldTopFailedQueries432 cut U h t rsel p),
    (actualOldStartupFlagGeometry432 t U halo).owner432
      (actualOldTopPhysicalFace432 cut h q)
      (actualOldTopFailedTouched432 U t _ (mappedFailed h p q hq))=
    (actualOldStartupFlagGeometry432 t U halo).owner432
      (actualOldTopPhysicalFace432 cut h q')
      (actualOldTopFailedTouched432 U t _ (mappedFailed h p q' hq'))

/-- Choose one actual failed candidate only after the exact
finite all-query roster is fixed. Resulting true owner is
independent of witness by original halo coherence. All
actual query/negative reads remain in the selected label. -/
def actualOldTopCompulsoryInitialOwner432
    (cut:Paper.Lattice N)(U:Config N.val)(t rsel:ℝ)(halo:ℕ)
    (P:ActualOldTopCompulsoryOwnerReceipt432 cut U t rsel halo)
    (h:ActualFirstSignedChannel432)(p:ActualOrdinarySclFace432 N)
    (hf:actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p=false):
    (actualOldStartupFlagGeometry432 t U halo).Owner432:=
  let hn:=actualOldTopFailedQueriesNonempty432 cut U h t rsel p hf
  let q:=Classical.choose hn
  (actualOldStartupFlagGeometry432 t U halo).owner432
    (actualOldTopPhysicalFace432 cut h q)
    (actualOldTopFailedTouched432 U t _ (P.mappedFailed h p q (Classical.choose_spec hn)))

/-- True actual signed channel row labels, each once. Only
dropped rows are compulsory; kept row scalar mask
differences remain the separate selected attachment bank. -/
def actualOldTopCompulsoryRowsForFinalK432
    (cut:Paper.Lattice N)(U:Config N.val)(t rsel:ℝ)(halo:ℕ)
    (P:ActualOldTopCompulsoryOwnerReceipt432 cut U t rsel halo)
    {K:Type}(R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U halo) K)(i:K):
    Finset (ActualFirstSignedChannel432×ActualOrdinarySclFace432 N):=by
  classical
  exact Finset.univ.filter fun q=>
    ∃hf:actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U q.1) t rsel q.2=false,
      actualOldTopCompulsoryInitialOwner432 cut U t rsel halo P q.1 q.2 hf∈R.members i

def actualOldTopCompulsoryExponentList432
    (row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)(z:ℂ)
    (cut:Paper.Lattice N)(U:Config N.val)(halo:ℕ)
    (P:ActualOldTopCompulsoryOwnerReceipt432 cut U t rsel halo)
    {K:Type}(R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U halo) K)(i:K):
    List ℂ:=
  (actualOldTopCompulsoryRowsForFinalK432 cut U t rsel halo P R i).toList.map fun q=>
    -z*(actualOldTopWilsonResidualChannel432 row bf t rsel cut U q.1 q.2:ℂ)

/-- Direct same-level original whole base client: actual
compulsory physical row list computed above, genuine
original selected scalar difference and actual region
lists still supplied. No replacement of the whole
decorated K by a product over initial owners. -/
def actualOldTopCompulsoryMergedBaseRoles432
    {Read K:Type}(row:ActualOrdinaryRowConstants)(bf t rsel:ℝ)(z:ℂ)
    (cut:Paper.Lattice N)(U:Config N.val)(halo:ℕ)
    (P:ActualOldTopCompulsoryOwnerReceipt432 cut U t rsel halo)
    (R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U halo) K)(i:K)
    (selectedDifferenceExponent:List ℂ)(originalDivisor:ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read))
    (completeReads:List Read):
    ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read) where
  compulsoryExponent:=actualOldTopCompulsoryExponentList432 row bf t rsel z cut U halo P R i
  selectedDifferenceExponent:=selectedDifferenceExponent
  originalDivisor:=originalDivisor
  regions:=regions
  completeReads:=completeReads

end Step17Source.Occupied.Marked
