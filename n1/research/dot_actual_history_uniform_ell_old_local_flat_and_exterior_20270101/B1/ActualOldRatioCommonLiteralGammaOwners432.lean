import ActualOldRatioCommonLiteralBaseRoster432
import B7ActualOldGammaFullOwnerRoster432

/-! Direct selected whole mandatory owner roster identity from
the SAME actual literal ratio graph quotient. Both charts retain
the original 500r B owner hull and original global seed set.
No equality of individual mandatory numerical factors is inferred
from this structural identity. Source only. -/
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

theorem actualOldRatioCommonLiteralGammaOwners432:
    actualOldGammaFullOwners432 sites r mult Ks OS L cut d c=
      actualOldGammaFullOwners432 sites r mult Ks OS' L cut d' c':=by
  classical
  ext o
  by_cases ho:o∈B
  · rw [actualOldGammaFullOwnerUnique432 sites r mult Ks OS L cut d c ⟨o,ho⟩,
      actualOldGammaFullOwnerUnique432 sites r mult Ks OS' L cut d' c' ⟨o,ho⟩]
    rw [actualPhysicalComponentOf_exact,actualPhysicalComponentOf_exact]
    let k:Old:=actualOldGlobalFullOwnerGasKey432 sites r mult Ks O ⟨o,ho⟩
    have h1:actualOldRatioLiteralOldKey432 mult B Ks O S ticket k=
        actualOldGlobalFullOwnerGasKey432 sites r mult Ks OS ⟨o,ho⟩:=Subtype.ext rfl
    have h2:actualOldRatioLiteralOldKey432 mult B Ks O S' ticket k=
        actualOldGlobalFullOwnerGasKey432 sites r mult Ks OS' ⟨o,ho⟩:=Subtype.ext rfl
    rw [←h1,←h2]
    exact actualOldRatioCommonLiteralOldKeyReach432 mult B Ks O S S' ticket h h' q hImage
      L cut D D' R0 RB hD hD' hNonempty u u' hu k
  · simp [actualOldGammaFullOwners432,ho]

end
end Step17Source.Occupied.Marked
