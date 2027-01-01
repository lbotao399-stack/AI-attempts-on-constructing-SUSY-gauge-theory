import B7ActualOldRatioNestedGramRead432
import ActualOldPhysicalRatioArbitraryMayerChainRegroup432

/-! Actual B7 nested ratio structural reads under complete
color changes on the SAME fixed physical link chain.
The identity completion singleton q may differ as a scalar
index; its projected physical link and its full padded
window never do. True actual selected active potentials
are link predicates times all three colors.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I Seed J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
  [Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "P" a=>actualOldAffineActivePotential432 T R sites r tree a
local notation "Neigh" q=>actualOldAffineGramNeighborRoster432 T R sites r tree q

theorem actualOldRatioActivePotentialColorBlind432(a:Row)(q q':Col)(h:q.1=q'.1):
    q∈P a↔q'∈P a:=by
  simp [actualOldAffineActivePotential432,h]

theorem actualOldRatioGramNeighborPhysicalColorBlind432(q q':Col)(h:q.1=q'.1):
    (Neigh q).image Prod.fst=(Neigh q').image Prod.fst:=by
  classical
  have he:(Finset.univ.filter (fun a:Row=>actualOldAffineRowSelected432 T R sites r tree a=true∧q∈P a))=
      Finset.univ.filter (fun a:Row=>actualOldAffineRowSelected432 T R sites r tree a=true∧q'∈P a):=by
    ext a
    simp [actualOldRatioActivePotentialColorBlind432 T R sites r tree a q q' h]
  unfold actualOldAffineGramNeighborRoster432
  rw [he,Finset.image_insert,Finset.image_insert,h]

variable (cutC:Paper.Lattice M)(w0:Windows J Col)(tc rsel:ℝ)

/-- Even exact whole primitive packet is color blind
at the requested physical column: all possible selected
rows are the same, and each actual row source already
takes its complete real active-color potential. -/
theorem actualOldRatioColumnPrimitiveColorBlind432(q q':Col)(h:q.1=q'.1):
    actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q=
      actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q':=by
  unfold actualOldAffineColumnPrimitiveRead432
  have he:(Finset.univ.filter (fun a:Row=>actualOldAffineRowSelected432 T R sites r tree a=true∧q∈P a))=
      Finset.univ.filter (fun a:Row=>actualOldAffineRowSelected432 T R sites r tree a=true∧q'∈P a):=by
    ext a
    simp [actualOldRatioActivePotentialColorBlind432 T R sites r tree a q q' h]
  rw [he]

/-- Actual old padded all-column window is the native
midpoint window of its physical stored link. It includes
all colors irrespective of the center's scalar color. -/
theorem actualOldRatioPaddedWindowColorBlind432(q q':Col)(h:q.1=q'.1):
    (actualOldReversePhysicalAllWindows432 (N:=N) step.L r).patch q=
      (actualOldReversePhysicalAllWindows432 (N:=N) step.L r).patch q':=by
  simp [actualOldReversePhysicalAllWindows432,h]

theorem actualOldRatioPaddedColumnPacketColorBlind432(q q':Col)(h:q.1=q'.1):
    actualOldAffinePaddedColumnFullCurrent432 T R sites r tree cutC w0 tc rsel q=
      actualOldAffinePaddedColumnFullCurrent432 T R sites r tree cutC w0 tc rsel q':=by
  unfold actualOldAffinePaddedColumnFullCurrent432
  rw [actualOldRatioPaddedWindowColorBlind432 T R sites r tree cutC w0 tc rsel q q' h]

/-- Exact physical projection of the full original ratio
nested columns. The original ordered full ratio labels
are kept numerically. Only the projected complete
physical read set is shown color independent. -/
theorem actualOldRatioNestedColumnsPhysicalColorBlind432
    (loc:J↪Col)(a b:RatioLabel Col J)
    (hFull:((ratioFullReads loc a).toFinset.image Prod.fst)=
      ((ratioFullReads loc b).toFinset.image Prod.fst))
    (hLeft:((actualOldRatioLeftGramPositions432 loc a).toFinset.image Prod.fst)=
      ((actualOldRatioLeftGramPositions432 loc b).toFinset.image Prod.fst)):
    (actualOldRatioFullNestedColumns432 T R sites r tree loc a).image Prod.fst=
      (actualOldRatioFullNestedColumns432 T R sites r tree loc b).image Prod.fst:=by
  classical
  unfold actualOldRatioFullNestedColumns432
  rw [Finset.image_union,Finset.image_union,hFull]
  congr 1
  ext e
  simp only [Finset.mem_image,Finset.mem_biUnion]
  constructor
  · rintro ⟨q,⟨x,hx,hq⟩,hqE⟩
    have hx0:x.1∈(actualOldRatioLeftGramPositions432 loc a).toFinset.image Prod.fst:=
      Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [hLeft] at hx0
    obtain ⟨x',hx',he⟩:=Finset.mem_image.mp hx0
    have hq0:e∈(Neigh x).image Prod.fst:=Finset.mem_image.mpr ⟨q,hq,hqE⟩
    rw [actualOldRatioGramNeighborPhysicalColorBlind432 T R sites r tree x x' he.symm] at hq0
    obtain ⟨q',hq',hqe⟩:=Finset.mem_image.mp hq0
    exact ⟨q',⟨x',hx',hq'⟩,hqe⟩
  · rintro ⟨q,⟨x,hx,hq⟩,hqE⟩
    have hx0:x.1∈(actualOldRatioLeftGramPositions432 loc b).toFinset.image Prod.fst:=
      Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [←hLeft] at hx0
    obtain ⟨x',hx',he⟩:=Finset.mem_image.mp hx0
    have hq0:e∈(Neigh x).image Prod.fst:=Finset.mem_image.mpr ⟨q,hq,hqE⟩
    rw [actualOldRatioGramNeighborPhysicalColorBlind432 T R sites r tree x x' he.symm] at hq0
    obtain ⟨q',hq',hqe⟩:=Finset.mem_image.mp hq0
    exact ⟨q',⟨x',hx',hq'⟩,hqe⟩

end
end Step17Source.Occupied.Marked
