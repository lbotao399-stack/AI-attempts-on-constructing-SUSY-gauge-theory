import Su2Joint.Pencil
import Su2Joint.Tags

/-! The exponential estimate from the physical rows directly. There are exactly twelve rows per lattice site. -/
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

theorem term_bound (A : Op n) (i : Slot n) :
    exterior (spinSize (Slot n) (h:=2) (by norm_num)) (term A i) ≤ 2*‖A‖ := by
  let s := spinSize (Slot n) (h:=2) (by norm_num)
  have he := (exterior_mul s (gen (Pi.single i 1)) (gen (A i))).trans (mul_le_mul
    (exterior_gen _ _) (exterior_gen _ _) (nonnegative _ _) (s.nonneg _))
  change _ ≤ (2 * len (Pi.single i 1 : Test (Slot n))) * (2 * len (A i)) at he
  rw [basis_length,mul_one] at he
  rw [term,exterior_scale,norm_div,norm_one,Complex.norm_ofNat]
  change 1/2 * exterior s _ ≤ _
  linarith [row_length A i]

theorem factor_cost (A : Op n) (L : List (Slot n)) :
    exterior (spinSize (Slot n) (h:=2) (by norm_num)) (factors A L) ≤
      Real.exp (2 * ‖A‖ * (L.length:ℝ)) := by
  induction L with
  | nil => simpa only [factors,List.map_nil,List.prod_nil,List.length_nil,Nat.cast_zero,
      mul_zero,Real.exp_zero] using exterior_one (spinSize (Slot n) (h:=2) (by norm_num))
  | cons i L ih =>
    rw [show factors A (i::L) = (1 + term A i) * factors A L by simp [factors],
      List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm _ (2 * ‖A‖),Real.exp_add]
    apply (exterior_mul _ _ _).trans
    refine mul_le_mul ?_ ih (nonnegative _ _) (Real.exp_pos _).le
    apply (exterior_add _ _ _).trans
    exact (add_le_add (exterior_one _) (term_bound A i)).trans
      ((add_comm _ _).le.trans (Real.add_one_le_exp _))

theorem weight_cost (A : Op n) :
    exterior (spinSize (Slot n) (h:=2) (by norm_num)) (weight A) ≤
      Real.exp (24 * ‖A‖ * (n:ℝ)^4) := by
  apply (factor_cost A Finset.univ.toList).trans_eq
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_congr (slotOrder n),Fintype.card_fin,
    slotCount_eq]
  push_cast
  congr 1
  ring

end XuGap.Su2Construction.Joint
end
