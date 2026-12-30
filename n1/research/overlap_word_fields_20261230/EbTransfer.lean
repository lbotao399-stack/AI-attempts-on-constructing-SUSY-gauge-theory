import EbOrder
import FdEnergyStep
import FdEstimate

/-! Move an arbitrary number of energy powers across the scalar form.
Each step costs one Schwartz derivative and one input energy power. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace SchwartzMap
open GoT GoT.Theory FieldReconstruction
namespace InsertionEstimate
variable {T : Theory} {B : MatrixForm T}

theorem sum_energy (T : Theory) (m n : ℕ) (v : T.U.smooth) :
    T.U.energy (m+n) v = T.U.energy m (T.U.energy n v) := by
  rw [PoincareRep.energy,pow_add,Module.End.mul_apply]
  rfl

theorem left_step (q : WeakTime T B) (V : T.L) (f : Test) (k : ℕ) (v w : T.U.smooth) :
    ‖B V f v (T.U.energy (k+1) w)‖ ≤
      ‖B V f (T.U.energy 1 v) (T.U.energy k w)‖ + ‖B V (dt 0 f) v (T.U.energy k w)‖ := by
  rw [Nat.add_comm k 1,sum_energy,q]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,one_mul])

theorem transfer (s : T.U.SpectrumIn forwardCone) (q : WeakTime T B) {V : T.L} {N m : ℕ}
    (a : Bilateral T B V N m) (k : ℕ) : Shifted T B V N m k := by
  induction k with
  | zero => exact a
  | succ k ih =>
    obtain ⟨C,r,p,c⟩ := ih
    obtain ⟨D,t,b,d⟩ := derivative_bound r
    refine ⟨C * D,t,mul_nonneg p b,fun f v w => ?_⟩
    have y := c f (T.U.energy 1 v) w
    rw [← iterate] at y
    have z := (c (dt 0 f) v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gain s (N+k) v) (mul_nonneg p (apply_nonneg _ _)))
      (norm_nonneg _))
    refine (left_step q V f k v w).trans ((add_le_add y z).trans ?_)
    rw [← add_mul,← add_mul,← mul_add,mul_assoc C D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (d f) p) (norm_nonneg _)) (norm_nonneg _)

#print axioms InsertionEstimate.sum_energy
#print axioms InsertionEstimate.left_step
#print axioms InsertionEstimate.transfer
end InsertionEstimate
