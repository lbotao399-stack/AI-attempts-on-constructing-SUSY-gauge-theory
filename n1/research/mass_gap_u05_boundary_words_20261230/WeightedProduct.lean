import BoundaryWords.WeightedSum
import BoundaryWords.SeaVacuum

/-! The free product has a submultiplicative size in the reference mass norm, prior to any charge or contact reduction. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}

theorem mon_times (m : ℝ) (l l' : List (Slot n)) :
    weighted m (mon l * mon l') = weighted m (mon l) * weighted m (mon l') := by
  have e : mon l * mon l' = mon (l ++ l') := by simp [mon]
  rw [e,weighted_mon,weighted_mon,weighted_mon,List.length_append,pow_add]

theorem left_word (m : ℝ) (l : List (Slot n)) (Q : Obs n) :
    weighted m (mon l * Q) ≤ weighted m (mon l) * weighted m Q := by
  conv_lhs => rw [coeff_expansion Q,Finset.mul_sum]
  apply (weighted_sum _ _ _).trans
  conv_rhs => rhs; rw [weighted]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_smul_comm,weighted_scale,mon_times,weighted_mon m r.toList,mul_left_comm]

theorem weighted_mul (m : ℝ) (P Q : Obs n) :
    weighted m (P * Q) ≤ weighted m P * weighted m Q := by
  conv_lhs => rw [coeff_expansion P,Finset.sum_mul]
  apply (weighted_sum _ _ _).trans
  conv_rhs => lhs; rw [weighted]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [smul_mul_assoc,weighted_scale,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [weighted_mon] using left_word m r.toList Q

theorem weighted_letter (m : ℝ) (i : Slot n) :
    weighted m (FreeAlgebra.ι ℂ i) = (Real.sqrt m)⁻¹ := by
  simpa only [mon,List.map_singleton,List.prod_singleton,List.length_singleton,pow_one] using
    weighted_mon m [i]

theorem weighted_const (n : ℕ) (m : ℝ) (c : ℂ) :
    weighted m (algebraMap ℂ (Obs n) c) = ‖c‖ := by
  rw [Algebra.algebraMap_eq_smul_one,weighted_scale,weighted_one,mul_one]

#print axioms BoundaryWords.mon_times
#print axioms BoundaryWords.left_word
#print axioms BoundaryWords.weighted_mul
#print axioms BoundaryWords.weighted_letter
#print axioms BoundaryWords.weighted_const

end BoundaryWords
end
