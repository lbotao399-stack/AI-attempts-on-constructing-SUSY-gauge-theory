import XuGap.PairTrace

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Original normalized envelopes for one word and its coordinate response

The density factor includes exactly one inverse partition function.
No inverse power of the vacuum coefficient occurs.
-/

variable (r : XuGap.ActualU1FiniteRegulator)

def activePairs (U : r.gaugeConfig) : PairData r.geometry.n :=
  fun a => pairWeight r a U

theorem active_nonneg (U : r.gaugeConfig) (a : List (Line r.geometry.n)) :
    0 ≤ activePairs r U a := pair_nonneg r a U

theorem word_envelope (U : r.gaugeConfig) (l : List (Line r.geometry.n)) :
    sourceFactor r U * ‖sourceWordAt U (l.map Line.row)‖ ≤
      pairedRoot (activePairs r U) (activePairs r U) l := by
  have h := Real.sqrt_le_sqrt (original_square r U l)
  rw [Real.sqrt_sq (mul_nonneg (sourceFactor_nn r U) (norm_nonneg _))] at h
  exact h.trans (paired_radical (active_nonneg r U) (active_nonneg r U) l)

theorem trace_square (U : r.gaugeConfig) (l : List (Line r.geometry.n)) :
    (sourceFactor r U * rowLength (response (centeredSource U) (l.map Line.row))) ^ 2 ≤
      ∑ i : r.slots, assign (coordinate i :: l) (fun a b => activePairs r U a * activePairs r U b) := by
  rw [mul_pow,response_square,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := original_square r U (coordinate i :: l)
  rw [mul_pow,← Complex.normSq_eq_norm_sq,List.map_cons] at h
  exact h

theorem response_envelope (U : r.gaugeConfig) (l : List (Line r.geometry.n)) :
    sourceFactor r U * rowLength (response (centeredSource U) (l.map Line.row)) ≤
      traceRoot (activePairs r U) l := by
  have h := Real.sqrt_le_sqrt (trace_square r U l)
  rw [Real.sqrt_sq (mul_nonneg (sourceFactor_nn r U) (rowLength_nn _))] at h
  exact h.trans (trace_radical (active_nonneg r U) l)

theorem reading_envelope (U : r.gaugeConfig) (l : List (Line r.geometry.n))
    (x : Test r.slots) (S : Finset ℝ) :
    sourceFactor r U * (∑ s ∈ S, ‖sourceWordAt U ((x ᵥ* atom U s) :: l.map Line.row)‖) ≤
      rowLength x * traceRoot (activePairs r U) l := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [sourceFactor,h,zero_div,zero_mul]
    exact mul_nonneg (rowLength_nn _) (traceRoot_nn _ _)
  have d := measured_variation h S (centeredSource U) x (l.map Line.row)
  refine (mul_le_mul_of_nonneg_left d (sourceFactor_nn r U)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (response_envelope r U l) (rowLength_nn _)

#print axioms XuGap.OriginalMeasure.Occupied.active_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.word_envelope
#print axioms XuGap.OriginalMeasure.Occupied.trace_square
#print axioms XuGap.OriginalMeasure.Occupied.response_envelope
#print axioms XuGap.OriginalMeasure.Occupied.reading_envelope

end XuGap.OriginalMeasure.Occupied
