import LocalBounds.StressCurl
/-! The symmetric mixed current has divergence equal to the gradient
of its metric trace. This calculation uses the full FZ equations,
before quotienting by any supercharge. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet S V τ)

def Compose.mixedSum (i a k b : Fin 2) :=
  (chargedCurrent M k b i a - M.deriv k b (M.J i a)) +
    (chargedCurrent M i a k b - M.deriv i a (M.J k b))

theorem Compose.stress_balance (i k a b : Fin 2) :
    M.deriv k b (mixedSum M i a i a) - M.deriv k a (mixedSum M i a i b) -
    M.deriv i b (mixedSum M i a k a) - M.deriv i a (mixedSum M i a k b) +
      (2:ℂ) • M.deriv i a (mixedSum M i b k a) = 0 := by
  have h := stress_curl M i k a b
  have e := congrArg (M.deriv k a) (stress_diag_right M i a b)
  have r := congrArg (M.deriv i b) (stress_diag_left M i k a)
  have t := congrArg (M.deriv i a) (stress_cross M i k a b)
  simp only [mixedSum,map_add,map_sub,map_smul,stress_dd M k b i a,
    stress_dd M k a i b,stress_dd M k a i a,stress_dd M i b i a] at h r t ⊢
  linear_combination (norm := module) (2:ℂ) • h + e - r + t

theorem Compose.fz_unshifted (κ : ℝ) (i a k b : Fin 2) :
    D1.fzTensor M κ 0 (i,a) (k,b) =
      (2 * Complex.I * κ)⁻¹ • mixedSum M i a k b := by
  rw [D1.fzTensor,D1.mixedCurrent_eq,D1.mixedCurrent_eq,smul_zero,add_zero]
  rfl

theorem Compose.fz_balance (κ : ℝ) (i k a b : Fin 2) :
    let S := D1.fzTensor M κ 0
    M.deriv k b (S (i,a) (i,a)) - M.deriv k a (S (i,a) (i,b)) -
    M.deriv i b (S (i,a) (k,a)) - M.deriv i a (S (i,a) (k,b)) +
      (2:ℂ) • M.deriv i a (S (i,b) (k,a)) = 0 := by
  dsimp only
  simp only [fz_unshifted,map_smul]
  linear_combination (norm := module) (2 * Complex.I * κ)⁻¹ • stress_balance M i k a b

#print axioms XuGap.Compose.stress_balance
#print axioms XuGap.Compose.fz_unshifted
#print axioms XuGap.Compose.fz_balance
end XuGap
