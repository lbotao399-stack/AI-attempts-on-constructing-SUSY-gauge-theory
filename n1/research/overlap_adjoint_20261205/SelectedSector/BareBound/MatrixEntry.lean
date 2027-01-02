import BareBound.Contraction

/-! Coordinate evaluation against a unit column in the physical Hilbert norm. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} (H : Op n)

theorem coordinate {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) (i j : I) :
    ‖M i j‖ ≤ ‖M‖ := by
  have a := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j 1)
  have b := (PiLp.norm_apply_le _ i).trans a
  simpa [Matrix.mulVec_single] using b

theorem coefficient {k : ℕ} (π : Equiv.Perm (Fin k)) : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> rw [h] <;> simp

end
end XuGap.BareBound
#print axioms XuGap.BareBound.coordinate
#print axioms XuGap.BareBound.coefficient
