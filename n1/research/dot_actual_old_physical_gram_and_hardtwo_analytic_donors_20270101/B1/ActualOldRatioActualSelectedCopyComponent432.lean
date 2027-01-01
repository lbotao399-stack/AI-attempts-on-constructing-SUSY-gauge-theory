import ActualOldRatioComponentIncomingCopyCount432
import ActualOldRatioActualSelectedProjectedGraphQuotient432

/-! Direct local incoming-count correspondence from the two
actual selected projected graphs to their SAME compressed physical
ratio graph. True original nonratio copy labels map identically,
not a replaced incoming exponent roster. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {E Seed K Optional C:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:E→ℕ)(N M:ℕ+)(L:ℕ)(cut:Paper.Lattice N)
variable (B:Finset Seed)(Ks:Finset K)(O O':Finset Optional)
local notation "S"=>actualOccupiedSelectedBank mult B Ks O
local notation "S'"=>actualOccupiedSelectedBank mult B Ks O'
local notation "V"=>ActualSelectedGasKey S
local notation "V'"=>ActualSelectedGasKey S'
variable (D:V→ActualOutputDecoratedRead N M)
variable (D':V'→ActualOutputDecoratedRead N M)
variable (Dc:C→ActualOutputDecoratedRead N M)
variable (p:V→C)(p':V'→C)
variable (hs:Function.Surjective p)(hs':Function.Surjective p')
variable (hD:∀x,projectedDecoratedSupport N M L cut (D x)=
    projectedDecoratedSupport N M L cut (Dc(p x)))
variable (hD':∀x,projectedDecoratedSupport N M L cut (D' x)=
    projectedDecoratedSupport N M L cut (Dc(p' x)))
variable (hd:∀i j:V,p i=p j→i≠j→(projectedDecoratedSupport N M L cut (Dc(p i))).Nonempty)
variable (hd':∀i j:V',p' i=p' j→i≠j→(projectedDecoratedSupport N M L cut (Dc(p' i))).Nonempty)
variable (u:V)(u':V')(hu:p u=p' u')
variable (hCopy:∀e:E,∀i:Fin(mult e),
    p(actualIncomingCopyKey mult B Ks O e i)=
      p'(actualIncomingCopyKey mult B Ks O' e i))

theorem actualOldRatioActualSelectedCopyComponent432(e:E)(i:Fin(mult e)):
    (actualPhysicalComponentOf N M L cut S D
       (actualIncomingCopyKey mult B Ks O e i)=actualPhysicalComponentOf N M L cut S D u)↔
    (actualPhysicalComponentOf N M L cut S' D'
       (actualIncomingCopyKey mult B Ks O' e i)=actualPhysicalComponentOf N M L cut S' D' u'):=by
  rw [actualPhysicalComponentOf_exact,actualPhysicalComponentOf_exact,
      actualOldRatioSelectedProjectedQuotientReach432 L cut D Dc p hs hD hd,
      actualOldRatioSelectedProjectedQuotientReach432 L cut D' Dc p' hs' hD' hd',
      hCopy e i,hu]

theorem actualOldRatioActualSelectedCopyFactorialProduct432:
    (∏e:E,((actualIncomingCountAt N M L cut mult B Ks O D e
      (actualPhysicalComponentOf N M L cut S D u)).factorial:ℂ)⁻¹)=
    ∏e:E,((actualIncomingCountAt N M L cut mult B Ks O' D' e
      (actualPhysicalComponentOf N M L cut S' D' u')).factorial:ℂ)⁻¹:=
  actualOldRatioIncomingCopyFactorialProduct_eq432 mult N M L cut B Ks O O' D D' _ _
    (actualOldRatioActualSelectedCopyComponent432 mult N M L cut B Ks O O' D D' Dc
      p p' hs hs' hD hD' hd hd' u u' hu hCopy)

end
end Step17Source.Occupied.Marked
