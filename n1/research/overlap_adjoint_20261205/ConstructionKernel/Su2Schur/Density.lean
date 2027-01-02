import Su2Schur.Finite
import Su2Joint.Volume

/-! The unnormalized coarse density is the full exterior exponential. Its norm includes all twelve rows at every coarse site. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero n] (A : Op n)

theorem precision_density (ha : Aᵀ = -A) (p : Bra (Slot n)) :
    ordered A p = ordered (0:Op n) (p * Joint.weight A) := by
  let K := (ordered (0:Op n)).comp (LinearMap.mulRight ℂ (Joint.weight A))
  have he : equation A K := by
    intro i q
    have ht := berezin_equation (0:Op n) (by simp) i (q * Joint.weight A)
    rw [show (0:Op n) i = 0 from rfl,gen,map_zero,zero_mul,map_zero,delete_product,
      delete_weight A ha i,← mul_assoc (involute q),last_letter,involute_involute,
      map_add] at ht
    change ordered (0:Op n) (gen (A i) * q * Joint.weight A) =
      -ordered (0:Op n) (contractLeft (coordinate i) q * Joint.weight A)
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (neg_eq_zero.mp ht.symm))
  have hu := Joint.unique A (ordered A) K (berezin_equation A ha) he (by
    intro f
    change ordered A (blade f) = ordered (0:Op n) (blade f * factors A _)
    rw [top_fixed,on_top A 0])
  exact DFunLike.congr_fun hu p

omit [NeZero n] in
theorem quadratic_term_bound {h : ℝ} (hh : 0 < h) (i : Slot n) :
    exterior (spinSize (Slot n) hh) (Joint.term A i) ≤ h^2 * ‖A‖ / 2 := by
  let s := spinSize (Slot n) hh
  have he := (exterior_mul s (gen (Pi.single i 1)) (gen (A i))).trans (mul_le_mul
    (exterior_gen _ _) (exterior_gen _ _) (nonnegative _ _) (s.nonneg _))
  change _ ≤ (h * len (Pi.single i 1 : Test (Slot n))) * (h * len (A i)) at he
  rw [basis_length,mul_one] at he
  rw [Joint.term,exterior_scale,norm_div,norm_one,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1/2)).trans
  have hk := mul_le_mul_of_nonneg_left (Joint.row_length A i) (sq_nonneg h)
  linarith

omit [NeZero n] in
theorem density_bound {h : ℝ} (hh : 0 < h) :
    exterior (spinSize (Slot n) hh) (Joint.weight A) ≤
      Real.exp (6 * (n:ℝ)^4 * h^2 * ‖A‖) := by
  have hl (L : List (Slot n)) :
      exterior (spinSize (Slot n) hh) (factors A L) ≤
        Real.exp (h^2 * ‖A‖ / 2 * (L.length:ℝ)) := by
    induction L with
    | nil => simpa only [factors,List.map_nil,List.prod_nil,List.length_nil,Nat.cast_zero,
        mul_zero,Real.exp_zero] using exterior_one (spinSize (Slot n) hh)
    | cons i L ih =>
      rw [show factors A (i::L) = (1 + Joint.term A i) * factors A L by simp [factors],
        List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm _ (h^2 * ‖A‖ / 2),
        Real.exp_add]
      apply (exterior_mul _ _ _).trans
      refine mul_le_mul ?_ ih (nonnegative _ _) (Real.exp_pos _).le
      apply (exterior_add _ _ _).trans
      exact (add_le_add (exterior_one _) (quadratic_term_bound A hh i)).trans
        ((add_comm _ _).le.trans (Real.add_one_le_exp _))
  apply (hl Finset.univ.toList).trans_eq
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_congr (slotOrder n),Fintype.card_fin,
    slotCount_eq]
  push_cast
  congr 1
  ring

end XuGap.Su2Construction.Schur
end
