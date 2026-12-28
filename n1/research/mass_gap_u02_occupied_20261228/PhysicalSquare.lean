import XuGap.PhysicalPairs
import XuGap.PositivePairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Square for the original physical states

Every occurrence contributes one of its two signed-pair rows to a
singleton word. The phase of each X drops out of its squared modulus.
-/

variable {n : ℕ}

def choiceSum : List (Line n) → (List (Test (Slot n)) → ℝ) → ℝ
  | [], g => g []
  | x::l, g => choiceSum l (fun s => g (x.row::s)) +
      choiceSum l (fun s => g (partner x.row::s))

theorem choice_squares (l : List (Line n)) (W : Ket (Slot n)) (a : Bra (Slot n)) :
    choiceSum l (fun s => Complex.normSq (actWord (slotX n) s W a)) = squares W l a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [choiceSum,squares]
    simp only [actWord_cons,slotX_apply,map_mul,Complex.normSq_neg,Complex.normSq_I,one_mul,ih]

variable [NeZero n] {U : Config n} {β : ℝ}

def PhysicalSquare (U : Config n) (Ω Ψ : Ket (Slot n)) : Prop :=
  (∀ a, pairElement Ω Ψ a = (pairedValue U a : ℂ) ∧ 0 ≤ pairedValue U a) ∧
  pairingTotal (pairedValue U) (chargeBasis n) = 1 ∧
  ∀ l, choiceSum l (fun s => Complex.normSq (fockForm Ω (actWord (slotX n) s Ψ))) =
    assign l (fun a b => pairedValue U a * pairedValue U b)

theorem physical_square (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    PhysicalSquare U (reference n) (original U) := by
  refine ⟨fun a => ⟨pair_element e ha a,paired_nonnegative e ha a⟩,charge_sum U e,?_⟩
  intro l
  simp only [reference_bra e,choice_squares,centered_square e ha]

theorem occupied_square {V : Ket (Slot n)} {l m : List (Test (Slot n))}
    (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (v : EmptyState V) (h : PairedFrame (posChir n) l) (q : PairedFrame (wilsonSpace U) m) :
    PhysicalSquare U (wedge l V) (wedge m V) := by
  rw [wedge,wedge,wedge_reference e h v,wedge_original e ha q v]
  exact physical_square e ha

#print axioms XuGap.OriginalMeasure.Occupied.choice_squares
#print axioms XuGap.OriginalMeasure.Occupied.physical_square
#print axioms XuGap.OriginalMeasure.Occupied.occupied_square

end XuGap.OriginalMeasure.Occupied
