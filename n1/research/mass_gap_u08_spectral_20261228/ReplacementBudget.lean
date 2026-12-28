import XuGap.CenteredVariation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Cost of the spectator replacements in positive paired integrals

Each position is retained with its own multiplicity. Repeated rows
and repeated singular heights are permitted.
-/

open MeasureTheory
variable {n : ℕ}

def replacementRoot (P : PairData n) (y : Line n) (l : List (Line n)) : ℝ :=
  ∑ i : Fin (l.map Line.row).length,
    rowLength ((l.map Line.row).get i) * pairedRoot P P (y :: l.eraseIdx i.val)

theorem replacementRoot_nn (P : PairData n) (y : Line n) (l : List (Line n)) :
    0 ≤ replacementRoot P y l :=
  sum_nonneg fun _ _ => mul_nonneg (rowLength_nn _) (pairedRoot_nn _ _ _)

variable (r : XuGap.ActualU1FiniteRegulator)

theorem source_word_budget (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    Budget ((linkMeasure r.geometry.n).restrict S)
      (fun U => sourceFactor r U * ‖sourceWordAt U (l.map Line.row)‖)
      (pairedRoot (pairIntegral r S) (pairIntegral r S) l) := by
  obtain ⟨u,v⟩ := paired_integral (actual_first_pairs r S) (actual_first_pairs r S) l
  exact (Budget.of_integral u v).weaken fun U => word_envelope r U l

theorem replacement_budget (y : Line r.geometry.n) (l : List (Line r.geometry.n))
    (S : Set r.gaugeConfig) :
    Budget ((linkMeasure r.geometry.n).restrict S)
      (fun U => sourceFactor r U * replacementSum U y.row (l.map Line.row))
      (replacementRoot (pairIntegral r S) y l) := by
  simp only [replacementSum,replacementRoot,Finset.mul_sum,List.eraseIdx_map]
  apply Budget.sum
  intro i _
  have h := (source_word_budget r (y :: l.eraseIdx i.val) S).scale
    (rowLength_nn ((l.map Line.row).get i))
  simp only [List.map_cons] at h
  exact h.weaken fun U => le_of_eq (mul_left_comm _ _ _)

theorem marked_response_budget (y : Line r.geometry.n) (l : List (Line r.geometry.n))
    (S : Set r.gaugeConfig) :
    Budget ((linkMeasure r.geometry.n).restrict S)
      (fun U => sourceFactor r U * markedResponse U y.row (l.map Line.row))
      (traceRoot (pairIntegral r S) (y :: l)) := by
  obtain ⟨u,v⟩ := trace_integral (actual_first_pairs r S) (y :: l)
  exact (Budget.of_integral u v).weaken fun U => response_envelope r U (y :: l)

#print axioms XuGap.OriginalMeasure.Occupied.replacementRoot_nn
#print axioms XuGap.OriginalMeasure.Occupied.source_word_budget
#print axioms XuGap.OriginalMeasure.Occupied.replacement_budget
#print axioms XuGap.OriginalMeasure.Occupied.marked_response_budget

end XuGap.OriginalMeasure.Occupied
