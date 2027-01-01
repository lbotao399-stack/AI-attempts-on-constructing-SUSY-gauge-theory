import ActualOldVisibleMarkedPhysicalJetBank432
import ActualOldVisiblePhysicalInputRawCharge432

/-! Direct retained bare marked-read producer from the original actual
complete chronological germ, original coefficientwise mixed jet and
the actual own-chiral finite exterior test. Its finite read roster is
the literal output exterior basis; no separate hRead or hSlot of that
basis is an input. The actual reading must identify its sample with the
Fields(3) bare derivative on this very germ. -/
noncomputable section
open Filter Topology
open scoped BigOperators Matrix
open ReadingFit WeightTurn OrderedIndex
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
namespace ActualOldVisiblePhysical432

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type} [Fintype E] [LinearOrder E]
variable {O : Type} [Fintype O] [LinearOrder O]

def actualBareMarkedReadFromPhysicalJet432
    (G : X → Finset E → CoeffExt (Out:=O)) (q : E → ZMod 4) (ch : O → ZMod 4)
    (m : ℕ) (x : X) (v : Fin m → X) (e : E)
    (l : ReadingFit.Word) (f : ReadingFit.Atom → O → ℂ) (norm : ℂ)
    (grade : ∀ᶠ z in 𝓝 x, actualOldMarkedBankGrade432 q ch (G z))
    (diff : ∀ o : Finset O, ContDiffAt ℝ m
      (fun z => actualOutputCoefficient o (G z {e})) x)
    (spin : ∀ p o, ch o ≠ actualReadingFitAtomCharge432 p → f p o = 0)
    (eigen value : ℂ) (hEigen : actualOldQuarterCharacter432 (q e) = eigen)
    (sample : value = norm * iteratedFDeriv ℝ m
       (fun z => actualBareTestRead432 l f (G z {e})) x v) :
    ActualBareMarkedRead value eigen l where
  E := E
  O := O
  J := Finset O
  q := q
  ch := ch
  F := fun _ => actualMarkedCoefficientJet432 G m x v
  e := e
  o := id
  s := fun o => norm * actualBareTestRead432 l f (actualOutputBasis o)
  grade := fun _ => actualMarkedCoefficientJet_grade432 G q ch m x v grade
  eigen_eq := hEigen
  value_eq := by
    rw [sample,actualBarePhysicalJetRead432 G m x v {e} l f diff]
    exact actualBareOneLabelRead_expansion432 l f (actualMarkedCoefficientJet432 G m x v) e norm
  slot := by
    intro o ho
    exact actualBareBasisRead_charge432 l f ch spin o (fun hz => ho (by simp [hz]))

variable {N : ℕ} [NeZero N]
local notation "S" => Slot N
local notation "SO" => SignedSlot S
variable [LinearOrder SO]

/-- Concrete original Words(1) own-chiral read, same stored physical
slot and signed species. The P± row support comes from the literal
actualColorSpinBlock (Paper.gammaFive) donor; do not infer it by
numerical cancellation of a full path sum. phi is the actual
unprojected physical atom test polynomial. -/
def actualOldOwnChiralMarkedReadFromPhysicalJet432
    (G : X → Finset E → CoeffExt (Out:=SO)) (q : E → ZMod 4)
    (m : ℕ) (x : X) (v : Fin m → X) (e : E)
    (l : ReadingFit.Word) (Pplus J Pminus : Matrix S S ℂ)
    (phi : ReadingFit.Atom → S → ℂ) (norm : ℂ)
    (hplus : ∀ i j, ¬ i.2.1.val < 2 → Pplus i j = 0)
    (hminus : ∀ i j, i.2.1.val < 2 → Pminus i j = 0)
    (hPhi : ∀ p i, phi p i ≠ 0 → i.2.1 = p.2.1)
    (grade : ∀ᶠ z in 𝓝 x, actualOldMarkedBankGrade432 q actualOldSignedCharge432 (G z))
    (diff : ∀ o : Finset SO, ContDiffAt ℝ m
      (fun z => actualOutputCoefficient o (G z {e})) x)
    (eigen value : ℂ) (hEigen : actualOldQuarterCharacter432 (q e) = eigen)
    (sample : value = norm * iteratedFDeriv ℝ m
      (fun z => actualBareTestRead432 l
        (actualBareAtomRead432 Pplus J Pminus phi) (G z {e})) x v) :
    ActualBareMarkedRead value eigen l :=
  actualBareMarkedReadFromPhysicalJet432 G q actualOldSignedCharge432 m x v e l
    (actualBareAtomRead432 Pplus J Pminus phi) norm grade diff
    (actualBareAtomRead_wrong432 Pplus J Pminus hplus hminus phi) eigen value hEigen sample

end ActualOldVisiblePhysical432
