import ActualOldRatioLiteralOccupiedSelectedRoster432
import ActualOldRatioActualSelectedProjectedGraphQuotient432

/-! Direct actual occupied selected graph quotient to the
physical ordered ratio-block key. Exact base roster includes
every original required, K, numbered exponent, and nonratio
optional key unchanged. Only the true ratio injection is
compressed. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {E Seed K Optional Ratio Block:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional][DecidableEq Ratio][DecidableEq Block]
variable (mult:E→ℕ)(B:Finset Seed)(Ks:Finset K)(O:Finset Optional)
variable (S:Finset Ratio)(ticket:Ratio↪Optional)
variable (h:Disjoint O (S.image ticket))(q:Ratio→Block)
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks (O∪S.image ticket)
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
local notation "Iso"=>actualOldRatioLiteralRosterEquiv432 mult B Ks O S ticket h
local notation "Compressed"=>Old⊕{b:Block//b∈S.image q}

def actualOldRatioLiteralBlockMap432(i:Key):Compressed:=
  match Iso.symm i with
  | .inl b=>.inl b
  | .inr r=>.inr ⟨q r.val,Finset.mem_image.mpr ⟨r.val,r.property,rfl⟩⟩

theorem actualOldRatioLiteralBlockMapOld432(i:Old):
    actualOldRatioLiteralBlockMap432 mult B Ks O S ticket h q (Iso (.inl i))=.inl i:=by
  simp [actualOldRatioLiteralBlockMap432]

theorem actualOldRatioLiteralBlockMapCopy432(e:E)(i:Fin(mult e)):
    actualOldRatioLiteralBlockMap432 mult B Ks O S ticket h q
      (actualIncomingCopyKey mult B Ks (O∪S.image ticket) e i)=
        .inl (actualIncomingCopyKey mult B Ks O e i):=by
  rw [←actualOldRatioLiteralIncomingCopy432 mult B Ks O S ticket h e i]
  exact actualOldRatioLiteralBlockMapOld432 mult B Ks O S ticket h q _

theorem actualOldRatioLiteralBlockMapSurj432:
    Function.Surjective (actualOldRatioLiteralBlockMap432 mult B Ks O S ticket h q):=by
  rintro (b|b)
  · exact ⟨Iso (.inl b),actualOldRatioLiteralBlockMapOld432 mult B Ks O S ticket h q b⟩
  · obtain ⟨r,hr,hr'⟩:=Finset.mem_image.mp b.property
    exact ⟨Iso (.inr ⟨r,hr⟩),by simp [actualOldRatioLiteralBlockMap432,Subtype.ext hr']⟩

variable {N M:ℕ+}(L:ℕ)(cut:Paper.Lattice N)
variable (Read:Key→ActualOutputDecoratedRead N M)
variable (R0:Old→ActualOutputDecoratedRead N M)
variable (RB:{b:Block//b∈S.image q}→ActualOutputDecoratedRead N M)

def actualOldRatioLiteralCompressedRead432:Compressed→ActualOutputDecoratedRead N M:=
  Sum.elim R0 RB

local notation "s"=>fun v=>projectedDecoratedSupport N M L cut (Read v)
local notation "t"=>fun v=>projectedDecoratedSupport N M L cut (actualOldRatioLiteralCompressedRead432 mult B Ks O S q R0 RB v)
local notation "p"=>actualOldRatioLiteralBlockMap432 mult B Ks O S ticket h q
variable (hSupport:∀i,s i=t(p i))
variable (hNonempty:∀b:{b:Block//b∈S.image q},(t(.inr b)).Nonempty)

theorem actualOldRatioLiteralBlockDuplicateNonempty432(i j:Key)(he:p i=p j)(hne:i≠j):
    (t(p i)).Nonempty:=by
  have hn:Iso.symm i≠Iso.symm j:=fun h=>hne (Iso.symm.injective h)
  unfold actualOldRatioLiteralBlockMap432 at he ⊢
  cases ei:Iso.symm i with
  | inl a=>
    cases ej:Iso.symm j with
    | inl b=>
      simp [ei,ej] at he
      exact (hn (ei.trans (he ▸ ej.symm))).elim
    | inr b=>simp [ei,ej] at he
  | inr a=>simpa only [ei] using hNonempty
      ⟨q a.val,Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩

theorem actualOldRatioLiteralSelectedGraphReach432(i j:Key):
    (actualProjectedDecoratedComponents N M L cut Read).Reachable i j↔
      (actualProjectedDecoratedComponents N M L cut
        (actualOldRatioLiteralCompressedRead432 mult B Ks O S q R0 RB)).Reachable (p i) (p j):=
  actualOldRatioSelectedProjectedQuotientReach432 L cut Read
    (actualOldRatioLiteralCompressedRead432 mult B Ks O S q R0 RB) p
    (actualOldRatioLiteralBlockMapSurj432 mult B Ks O S ticket h q) hSupport
    (actualOldRatioLiteralBlockDuplicateNonempty432 mult B Ks O S ticket h q L cut Read R0 RB hNonempty) i j

end
end Step17Source.Occupied.Marked
