import ActualOldRatioCommonLiteralGammaOwners432
import B7ActualOldGammaOptionalScalarPartition432

/-! Direct actual selected current optional remainder (nonratio)
roster identity across two fixed nonempty physical ratio block
selections. The true ratio key injection is disjoint from the
unchanged original optional roster. No numeric cofactor equality
unless original actual chart/guard values also agree. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {N M:ℕ+}{Seed E K Optional Ratio Block:Type}[Fintype Seed]
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional][DecidableEq Ratio][DecidableEq Block]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
local notation "B"=>actualOldGlobalFullOwnerRoster432 sites r
variable (mult:E→ℕ)(Ks:Finset K)(O:Finset Optional)
variable (S S':Finset Ratio)(ticket:Ratio↪Optional)
variable (h:Disjoint O (S.image ticket))(h':Disjoint O (S'.image ticket))
variable (q:Ratio→Block)(hImage:S.image q=S'.image q)
local notation "OS"=>O∪S.image ticket
local notation "OS'"=>O∪S'.image ticket
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks OS
local notation "Full'"=>actualOccupiedSelectedBank mult B Ks OS'
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
local notation "Key'"=>ActualSelectedGasKey Full'
local notation "p"=>actualOldRatioLiteralBlockMap432 mult B Ks O S ticket h q
local notation "p'"=>actualOldRatioCommonLiteralOtherMap432 mult B Ks O S S' ticket h' q hImage
variable (L:ℕ)(cut:Paper.Lattice N)
variable (d:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (d':Key'→ActualOrdinaryDecoratedRead N.val M.val)
local notation "D"=>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Ks OS cut d
local notation "D'"=>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Ks OS' cut d'
variable (R0:Old→ActualOutputDecoratedRead N M)
variable (RB:{b:Block//b∈S.image q}→ActualOutputDecoratedRead N M)
local notation "Dc"=>actualOldRatioLiteralCompressedRead432 mult B Ks O S q R0 RB
variable (hD:∀i,projectedDecoratedSupport N M L cut (D i)=projectedDecoratedSupport N M L cut (Dc(p i)))
variable (hD':∀i,projectedDecoratedSupport N M L cut (D' i)=projectedDecoratedSupport N M L cut (Dc(p' i)))
variable (hNonempty:∀b:{b:Block//b∈S.image q},
    (projectedDecoratedSupport N M L cut (RB b)).Nonempty)
variable (u:Key)(u':Key')(hu:p u=p' u')
local notation "c"=>actualPhysicalComponentOf N M L cut Full D u
local notation "c'"=>actualPhysicalComponentOf N M L cut Full' D' u'
local notation "Opt"=>actualOldGammaCurrentOptional432 sites r mult Ks OS L cut d c
local notation "Opt'"=>actualOldGammaCurrentOptional432 sites r mult Ks OS' L cut d' c'

theorem actualOldRatioCommonLiteralGammaNonRatioOptional432:
    Opt∩O=Opt'∩O:=by
  classical
  ext a
  by_cases ha:a∈O
  · simp only [Finset.mem_inter,ha,and_true]
    let ka:Old:=actualOldCurrentOptionalGasKey432 sites r mult Ks O ⟨a,ha⟩
    let kaS:Key:=actualOldCurrentOptionalGasKey432 sites r mult Ks OS ⟨a,Finset.mem_union_left _ ha⟩
    let kaS':Key':=actualOldCurrentOptionalGasKey432 sites r mult Ks OS' ⟨a,Finset.mem_union_left _ ha⟩
    have he:actualOldRatioLiteralOldKey432 mult B Ks O S ticket ka=kaS:=Subtype.ext rfl
    have he':actualOldRatioLiteralOldKey432 mult B Ks O S' ticket ka=kaS':=Subtype.ext rfl
    rw [actualOldGammaCurrentOptionalMem432 sites r mult Ks OS L cut d c
      ⟨a,Finset.mem_union_left _ ha⟩,actualOldGammaCurrentOptionalMem432 sites r mult Ks OS' L cut d' c'
      ⟨a,Finset.mem_union_left _ ha⟩]
    change kaS∈c.val↔kaS'∈c'.val
    rw [actualSelectedGasComponent_mem,actualSelectedGasComponent_mem,←he,←he']
    have heq:=actualOldRatioCommonLiteralOldKeyReach432 mult B Ks O S S' ticket h h' q hImage
      L cut D D' R0 RB hD hD' hNonempty u u' hu ka
    constructor
    · intro hc;exact (heq.mp hc.symm).symm
    · intro hc;exact (heq.mpr hc.symm).symm
  · simp [ha]

theorem actualOldRatioGammaOptionalRemainderLiteral432:
    Opt \ S.image ticket=Opt∩O:=by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp ha
    have hs:a∈OS:=(Finset.mem_filter.mp hm).1
    exact Finset.mem_inter.mpr ⟨hm,(Finset.mem_union.mp hs).resolve_right hn⟩
  · intro ha
    obtain ⟨hm,ho⟩:=Finset.mem_inter.mp ha
    exact Finset.mem_sdiff.mpr ⟨hm,fun hs=>(Finset.disjoint_left.mp h) ho hs⟩

end
end Step17Source.Occupied.Marked
