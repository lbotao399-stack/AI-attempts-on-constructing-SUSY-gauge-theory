import BoundaryWords.WeightedProduct
import BoundaryWords.Degree
import PairedWords.OrderedBasis

/-! The loss from contact expansion depends on the fixed degree alone. The contact kernel has operator norm one for every volume. -/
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

theorem entry_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1:ℂ)
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec v)
  simpa [Matrix.mulVec,dotProduct,v,EuclideanSpace.single_apply,mul_ite] using h

theorem charge_bound [NeZero n] (i j : Slot n) : ‖contact i j‖ ≤ 1 :=
  (entry_bound charge i j).trans_eq (charge_norm n)

theorem inverse_root (p : 0 < m) (b : m ≤ 1) : 1 ≤ (Real.sqrt m)⁻¹ :=
  one_le_inv₀ (Real.sqrt_pos.mpr p) |>.mpr (Real.sqrt_le_one.mpr b)

theorem contraction_sum [NeZero n] (i : Slot n) (l : List (Slot n))
    {H : ℝ}
    (g : ∀ j : Fin l.length, weighted m (orderWord (l.eraseIdx j)) ≤ H) :
    weighted m (∑ j : Fin l.length,
      ((-1 : ℂ)^j.val * contact i l[j]) • orderWord (l.eraseIdx j)) ≤ (l.length:ℝ)*H := by
  apply (weighted_sum _ _ _).trans
  calc
    _ ≤ ∑ _j : Fin l.length, H := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [weighted_scale,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact (mul_le_mul (charge_bound _ _) (g j) (weighted_pos _ _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

#print axioms BoundaryWords.entry_bound
#print axioms BoundaryWords.charge_bound
#print axioms BoundaryWords.inverse_root
#print axioms BoundaryWords.contraction_sum

end BoundaryWords
end
