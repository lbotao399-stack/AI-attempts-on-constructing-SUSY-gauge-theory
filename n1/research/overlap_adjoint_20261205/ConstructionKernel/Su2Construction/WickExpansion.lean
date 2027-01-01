import Su2Construction.WickRule
import Su2Construction.WordLift

/-! The exact recursion for disjoint pairings. At every step retain
the first letter or pair it with one and only one later letter. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

open CliffordAlgebra
variable {n k : ℕ}

theorem delete_positions (u : Test (Slot n)) (f : Fin (k+1) → Test (Slot n)) :
    contractLeft (contactForm n u) (blade f) =
      ∑ j, ((-1:ℂ)^j.val * contactForm n u (f j)) •
        blade (fun i => f (j.succAbove i)) := by
  induction k with
  | zero =>
    rw [blade_head,blade_nil,mul_one,Fin.sum_univ_one,blade_nil]
    change CliffordAlgebra.contractLeft (contactForm n u) (CliffordAlgebra.ι _ _) = _
    rw [contractLeft_ι,Algebra.algebraMap_eq_smul_one]
    simp
  | succ k ih =>
    rw [blade_head]
    change CliffordAlgebra.contractLeft (contactForm n u) (CliffordAlgebra.ι _ _ * _) = _
    rw [contractLeft_ι_mul,ih,Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.zero_succAbove]
    rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : j.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)
    rw [blade_head (fun i => f (j.succ.succAbove i)),h]
    simp only [Fin.succ_succAbove_succ,Fin.val_succ,pow_succ,mul_neg_one,
      neg_mul,neg_smul,Algebra.mul_smul_comm]
    rfl

theorem wick_expansion (z : ℂ) (f : Fin (k+2) → Test (Slot n)) :
    wick n z (blade f) =
      gen (f 0) * wick n z (blade (fun j : Fin (k+1) => f j.succ)) -
        z • ∑ j : Fin (k+1), ((-1:ℂ)^j.val * contactForm n (f 0) (f j.succ)) •
          wick n z (blade (fun i => f (j.succAbove i).succ)) := by
  rw [blade_head,wick_step,delete_positions,map_sum]
  simp only [map_smul]

theorem wick_single (z : ℂ) (f : Fin 1 → Test (Slot n)) :
    wick n z (blade f) = blade f := by
  rw [blade_head,blade_nil,mul_one,wick_letter]

end XuGap.Su2Construction
end
