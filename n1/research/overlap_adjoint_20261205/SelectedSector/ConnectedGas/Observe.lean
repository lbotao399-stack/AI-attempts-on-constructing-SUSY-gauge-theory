import ConnectedGas.OneList
import OriginalActualWickTablePolynomial851

/-! Keep the two surrounding lists in order. A single transfer extracts the output coefficient from the middle exterior algebra, with all cross contractions. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open CanonicalBlocks ActualWickOrderedRecords851
variable {S T : Type} [DecidableEq S] [DecidableEq T]
    (slot : S → T) (c : T → T → ℂ)
    (skew : ∀ i j, c (slot i) (slot j) + c (slot j) (slot i) = 0)

open ActualWickTablePolynomial851 ActualWickLiteralPathExpansion851 ActualExteriorCoefficientRead851
variable {Y : Type} [Fintype Y] [LinearOrder Y] (a : T → Y → ℂ) (p r : List T) (y : Finset Y)

def observe : space S →ₗ[ℂ] ℂ :=
  (actualOutputCoefficient y).comp
    ((actualOpenTransfer (actualOpenKernel (fun _ => (Finset.univ : Finset Y).toList)
      a (fun _ q => q) (signedBasis Y))).toLinearMap.comp
        ((ops c p).comp ((LinearMap.applyₗ (ops c r 1)).comp
          (wick slot c skew).toLinearMap)))

theorem observe_word (l : List S) :
    observe slot c skew a p r y (wedge l) =
      actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c
        (p ++ l.map slot ++ r) y := by
  rw [actualTableRead,← ops_state,ops_append,ops_append,Module.End.mul_apply,
    Module.End.mul_apply,← wick_word slot c skew]
  rfl

theorem observe_empty (l : List S) :
    observe slot c skew a [] [] y (wedge l) =
      actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c (l.map slot) y := by
  rw [observe_word,List.nil_append,List.append_nil]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.observe
#print axioms XuGap.ConnectedGas.observe_word
#print axioms XuGap.ConnectedGas.observe_empty
