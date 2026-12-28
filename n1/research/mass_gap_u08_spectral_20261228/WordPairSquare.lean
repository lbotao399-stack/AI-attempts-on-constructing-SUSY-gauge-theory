import XuGap.MarkedRemainder
import XuGap.IntegratedSquare
import XuGap.CoordinateLine

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A single chiral source word inside the undivided physical square
-/

variable {n : ℕ}

theorem choices_nonnegative (l : List (Line n)) (F : List (Test (Slot n)) → ℝ)
    (h : ∀ s, 0 ≤ F s) : 0 ≤ choiceSum l F := by
  induction l generalizing F with
  | nil => exact h []
  | cons x l ih =>
    rw [choiceSum]
    exact add_nonneg (ih _ fun _ => h _) (ih _ fun _ => h _)

theorem choices_dominate (l : List (Line n)) (F : List (Test (Slot n)) → ℝ)
    (h : ∀ s, 0 ≤ F s) : F (l.map Line.row) ≤ choiceSum l F := by
  induction l generalizing F with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [choiceSum,List.map_cons]
    exact (ih (fun s => F (x.row::s)) fun _ => h _).trans
      (le_add_of_nonneg_right (choices_nonnegative l _ fun _ => h _))

variable [NeZero n] {U : Config n} {β : ℝ}

theorem physical_word (e : Even n) (l : List (Test (Slot n))) :
    sourceWordAt U l = fockForm (reference n) (actWord (slotX n) l (original U)) := by
  have t := phi_coefficient (reference n) (original U) l.get
  rw [phi_unitary e,chart_original,← letters_blade,List.ofFn_get] at t
  exact t

theorem chiral_square (e : Even n) (ha : gaugeDensity β U ≠ 0) (l : List (Line n)) :
    Complex.normSq (sourceWordAt U (l.map Line.row)) ≤
      assign l (fun a b => pairedValue U a * pairedValue U b) := by
  rw [physical_word e,← (physical_square e ha).2.2 l]
  exact choices_dominate l (fun s => Complex.normSq (fockForm (reference n)
    (actWord (slotX n) s (original U)))) (fun _ => Complex.normSq_nonneg _)

variable (r : XuGap.ActualU1FiniteRegulator)

def sourceFactor (U : r.gaugeConfig) := gaugeDensity r.beta U / partition r

theorem sourceFactor_nn (U : r.gaugeConfig) : 0 ≤ sourceFactor r U :=
  div_nonneg (density_nonneg _ _) (partition_pos r).le

theorem sourceFactor_cast (U : r.gaugeConfig) :
    (sourceFactor r U : ℂ) = scalarWeight r U := by
  rw [sourceFactor,Complex.ofReal_div,scalarWeight,actual_partition]

theorem sourceFactor_norm (U : r.gaugeConfig) :
    ‖scalarWeight r U‖ = sourceFactor r U := by
  rw [← sourceFactor_cast,Complex.norm_real,Real.norm_of_nonneg (sourceFactor_nn r U)]

theorem original_square (U : r.gaugeConfig) (l : List (Line r.geometry.n)) :
    (sourceFactor r U * ‖sourceWordAt U (l.map Line.row)‖) ^ 2 ≤
      assign l (fun a b => pairWeight r a U * pairWeight r b U) := by
  have d : assign l (fun a b => pairWeight r a U * pairWeight r b U) =
      sourceFactor r U ^ 2 * assign l (fun a b => pairedValue U a * pairedValue U b) := by
    rw [← assign_scale]
    congr 1
    funext a b
    change sourceFactor r U * pairedValue U a * (sourceFactor r U * pairedValue U b) = _
    ring
  rw [d,mul_pow,← Complex.normSq_eq_norm_sq]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [sourceFactor,h]
  exact mul_le_mul_of_nonneg_left (chiral_square r.geometry.even h l) (sq_nonneg _)

#print axioms XuGap.OriginalMeasure.Occupied.choices_nonnegative
#print axioms XuGap.OriginalMeasure.Occupied.choices_dominate
#print axioms XuGap.OriginalMeasure.Occupied.physical_word
#print axioms XuGap.OriginalMeasure.Occupied.chiral_square
#print axioms XuGap.OriginalMeasure.Occupied.sourceFactor_nn
#print axioms XuGap.OriginalMeasure.Occupied.sourceFactor_cast
#print axioms XuGap.OriginalMeasure.Occupied.sourceFactor_norm
#print axioms XuGap.OriginalMeasure.Occupied.original_square

end XuGap.OriginalMeasure.Occupied
