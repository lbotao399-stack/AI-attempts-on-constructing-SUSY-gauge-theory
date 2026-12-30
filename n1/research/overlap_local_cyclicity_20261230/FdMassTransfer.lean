import FdMassSteps
import EbTransfer

/-!
# Transfer all bra powers using the exact profile seminorm and the weak time identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A S : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {j N m : ℕ} {C : ℝ}

def InputMass (S : MatrixForm T) (V : T.L) (j N m : ℕ) (C : ℝ) : Prop :=
  ∀ f v w, ‖S V f v w‖ ≤
    C * sliceMass j f * ‖(T.U.energy N v : T.H)‖ * ‖(T.U.energy m w : T.H)‖

theorem mass_transfer (s : T.U.SpectrumIn forwardCone) (e : WeakTime T S)
    (p : 0 ≤ C) (b : InputMass S V j N m C) (k : ℕ) :
    ∀ f v w, ‖S V f v (T.U.energy k w)‖ ≤
      2^k * C * operatorMass j k f * ‖(T.U.energy (N+k) v : T.H)‖ * ‖(T.U.energy m w : T.H)‖ := by
  induction k with
  | zero =>
    intro f v w
    rw [pow_zero,one_mul,op_zero]
    exact b f v w
  | succ k h =>
    intro f v w
    have y := h f (T.U.energy 1 v) w
    rw [← iterate] at y
    have a := mul_nonneg (show 0 ≤ (2:ℝ)^k by positivity) p
    have q := mul_nonneg a (op_pos j (k+1) f)
    have z := h (dt 0 f) v w
    refine (left_step e V f k v w).trans ((add_le_add y z).trans ?_)
    rw [pow_succ',mul_assoc (2:ℝ) (2 ^ k) C,mul_assoc (2:ℝ) (2 ^ k * C),mul_assoc (2:ℝ)
      (2^k*C*operatorMass j (k+1) f),mul_assoc (2:ℝ) (_ * ‖(T.U.energy (N+(k+1)) v : T.H)‖),two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (op_step j k f) a) (norm_nonneg _)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
        (op_derivative j k f) a) (gain s (N+k) v) (norm_nonneg _) q) (norm_nonneg _))

#print axioms FieldReconstruction.InputMass
#print axioms FieldReconstruction.mass_transfer
end FieldReconstruction
