import ActualOldRatioCommonLiteralSelectedBlocks432

/-! Literal retained nonratio keys and mandatory owners under
same physical ratio quotient (not just numbered exponent
copies). Actual component reachability preserves every one
old base key, including B, K, and nonratio optional. This is
a structural membership statement, not equality of their
numerical values or tag guards. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {E Seed K Optional Ratio Block:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional][DecidableEq Ratio][DecidableEq Block]
variable (mult:E→ℕ)(B:Finset Seed)(Ks:Finset K)(O:Finset Optional)
variable (S S':Finset Ratio)(ticket:Ratio↪Optional)
variable (h:Disjoint O (S.image ticket))(h':Disjoint O (S'.image ticket))
variable (q:Ratio→Block)(hImage:S.image q=S'.image q)
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks (O∪S.image ticket)
local notation "Full'"=>actualOccupiedSelectedBank mult B Ks (O∪S'.image ticket)
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
local notation "Key'"=>ActualSelectedGasKey Full'
local notation "Compressed"=>Old⊕{b:Block//b∈S.image q}
local notation "p"=>actualOldRatioLiteralBlockMap432 mult B Ks O S ticket h q
local notation "p'"=>actualOldRatioCommonLiteralOtherMap432 mult B Ks O S S' ticket h' q hImage
local notation "old"=>actualOldRatioLiteralOldKey432 mult B Ks O S ticket
local notation "old'"=>actualOldRatioLiteralOldKey432 mult B Ks O S' ticket

theorem actualOldRatioCommonLiteralOldKeyMap432(i:Old):p(old i)=p'(old' i):=by
  unfold actualOldRatioCommonLiteralOtherMap432
  have h1:=actualOldRatioLiteralBlockMapOld432 mult B Ks O S ticket h q i
  have h2:=actualOldRatioLiteralBlockMapOld432 mult B Ks O S' ticket h' q i
  change p(old i)=.inl i at h1
  change actualOldRatioLiteralBlockMap432 mult B Ks O S' ticket h' q (old' i)=.inl i at h2
  rw [h1,h2]
  rfl

variable {N M:ℕ+}(L:ℕ)(cut:Paper.Lattice N)
variable (D:Key→ActualOutputDecoratedRead N M)(D':Key'→ActualOutputDecoratedRead N M)
variable (R0:Old→ActualOutputDecoratedRead N M)
variable (RB:{b:Block//b∈S.image q}→ActualOutputDecoratedRead N M)
local notation "Dc"=>actualOldRatioLiteralCompressedRead432 mult B Ks O S q R0 RB
local notation "s"=>fun i=>projectedDecoratedSupport N M L cut (D i)
local notation "s'"=>fun i=>projectedDecoratedSupport N M L cut (D' i)
local notation "t"=>fun i=>projectedDecoratedSupport N M L cut (Dc i)
variable (hD:∀i,s i=t(p i))(hD':∀i,s' i=t(p' i))
variable (hNonempty:∀b:{b:Block//b∈S.image q},
    (projectedDecoratedSupport N M L cut (RB b)).Nonempty)
variable (u:Key)(u':Key')(hu:p u=p' u')

theorem actualOldRatioCommonLiteralOldKeyReach432(i:Old):
    (actualProjectedDecoratedComponents N M L cut D).Reachable (old i) u↔
      (actualProjectedDecoratedComponents N M L cut D').Reachable (old' i) u':=by
  have h1:=actualOldRatioSelectedProjectedQuotientReach432 L cut D Dc p
    (actualOldRatioLiteralBlockMapSurj432 mult B Ks O S ticket h q) hD
    (actualOldRatioLiteralBlockDuplicateNonempty432 mult B Ks O S ticket h q
      L cut D R0 RB hNonempty) (old i) u
  have h2:=actualOldRatioSelectedProjectedQuotientReach432 L cut D' Dc p'
    (actualOldRatioCommonLiteralOtherMapSurj432 mult B Ks O S S' ticket h' q hImage) hD'
    (actualOldRatioCommonLiteralOtherDuplicate432 mult B Ks O S S' ticket h' q hImage
      L cut D' R0 RB hNonempty) (old' i) u'
  rw [h1,h2,actualOldRatioCommonLiteralOldKeyMap432 mult B Ks O S S' ticket h h' q hImage,hu]

theorem actualOldRatioCommonLiteralBaseRoster432:
    (Finset.univ.filter fun i:Old=>
      (actualProjectedDecoratedComponents N M L cut D).Reachable (old i) u)=
    (Finset.univ.filter fun i:Old=>
      (actualProjectedDecoratedComponents N M L cut D').Reachable (old' i) u'):=by
  classical
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact actualOldRatioCommonLiteralOldKeyReach432 mult B Ks O S S' ticket h h' q hImage
    L cut D D' R0 RB hD hD' hNonempty u u' hu i

end
end Step17Source.Occupied.Marked
