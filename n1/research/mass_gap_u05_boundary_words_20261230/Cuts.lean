import PairedWords.MoveOrder
import LatticeMove.Mirror

/-! Annihilation on either end of the same free polynomial. The rear operator includes a parity sign. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}

def extendWords (F : List (Slot n) → Obs n) : Obs n →ₗ[ℂ] Obs n :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) => F l.toList) ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap

theorem extend_mon (F : List (Slot n) → Obs n) (w : List (Slot n)) :
    extendWords F (mon w) = F w := by
  rw [extendWords,LinearMap.comp_apply]
  erw [equiv_mon,Finsupp.linearCombination_single]
  rw [one_smul]
  rfl

def removeLetter (f : Slot n → ℂ) (w : List (Slot n)) :=
  ∑ j : Fin w.length, ((-1:ℂ)^j.val * f w[j]) • mon (w.eraseIdx j)

def leftCut (f : Slot n → ℂ) : Obs n →ₗ[ℂ] Obs n :=
  extendWords (removeLetter f)

def rearCut (f : Slot n → ℂ) : Obs n →ₗ[ℂ] Obs n :=
  extendWords (fun w => (-1:ℂ)^w.length • removeLetter f w)

theorem front_mon (f : Slot n → ℂ) (w : List (Slot n)) :
    leftCut f (mon w) = removeLetter f w := extend_mon _ _

theorem rear_mon (f : Slot n → ℂ) (w : List (Slot n)) :
    rearCut f (mon w) = (-1:ℂ)^w.length • leftCut f (mon w) := by
  rw [rearCut,extend_mon,front_mon]

#print axioms BoundaryWords.extendWords
#print axioms BoundaryWords.extend_mon
#print axioms BoundaryWords.removeLetter
#print axioms BoundaryWords.leftCut
#print axioms BoundaryWords.rearCut
#print axioms BoundaryWords.front_mon
#print axioms BoundaryWords.rear_mon

end BoundaryWords
end
