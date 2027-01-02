import Su2Joint.Factors
import Su2Construction.TestSeparation
import Su2Construction.WordLift

/-! The skew condition supplies both equal halves of the logarithmic derivative. Multiplication at top degree is unchanged. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

theorem column_expansion (A : Op n) (i : Slot n) :
    ∑ j, A j i • gen (Pi.single j 1) = gen (Aᵀ i) := by
  have he (j : Slot n) : (1 : Op n) j = Pi.single j 1 := by
    funext k
    exact Matrix.one_eq_pi_single
  simp_rw [← he]
  exact (gen_rows 1 (Aᵀ i)).trans (by rw [Matrix.vecMul_one])

theorem delete_weight (A : Op n) (h : Aᵀ = -A) (i : Slot n) :
    contractLeft (coordinate i) (weight A) = gen (A i) * weight A := by
  rw [weight,delete_factors,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  congr 1
  simp only [term,map_smul,delete_pair,← Finset.smul_sum,Finset.sum_sub_distrib,
    column_expansion,h,show (-A) i = -(A i) from rfl]
  rw [show gen (-(A i)) = -gen (A i) from map_neg _ _, sub_neg_eq_add]
  have hd : ∑ j : Slot n, (Pi.single j 1 : Test (Slot n)) i • gen (A j) = gen (A i) := by
    simp [Pi.single_apply,ite_smul]
  rw [hd,← two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]

theorem top_fixed (A : Op n) (L : List (Slot n)) (f : Fin (slotCount n) → Test (Slot n)) :
    blade f * factors A L = blade f := by
  induction L with
  | nil => simp [factors]
  | cons j L ih =>
    have he : blade f * gen (Pi.single j 1) = 0 := by
      rw [← blade_snoc]
      apply high_blade
      rw [Fintype.card_congr (slotOrder n),Fintype.card_fin]
      exact Nat.lt_succ_self _
    rw [show factors A (j::L) = (1 + term A j) * factors A L by simp [factors],
      ← mul_assoc,mul_add,mul_one,term,mul_smul_comm,← mul_assoc,he,zero_mul,smul_zero,
      add_zero,ih]

end XuGap.Su2Construction.Joint
end
