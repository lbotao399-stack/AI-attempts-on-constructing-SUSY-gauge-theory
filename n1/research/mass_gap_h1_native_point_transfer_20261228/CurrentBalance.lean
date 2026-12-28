import D4Bridge.CurrentColumns

/-! The divergence before trace recovery is a derivative of its own scalar trace. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (M : PointMultiplet S V τ)

theorem charge_through_pair (k a b : Fin 2) (x : V) :
    M.Q k (M.bar a (M.bar b x)) =
      (2:ℂ) • (M.deriv k a (M.bar b x) - M.deriv k b (M.bar a x)) +
        M.bar a (M.bar b (M.Q k x)) := by
  have h := congrArg (M.bar a) (M.mixed k b x)
  rw [map_add,map_smul,stress_b_deriv] at h
  linear_combination (norm := module) M.mixed k a (M.bar b x) - h

theorem charge_pair_swap (i k a b : Fin 2) :
    M.bar a (M.bar b (M.Q k (M.J i a))) = M.bar a (M.bar b (M.Q i (M.J k a))) := by
  have h := congrArg (M.bar b) (stress_conjugate M i k a)
  rw [map_sub,map_smul,eq_neg_of_add_eq_zero_left (stress_b_pair M b a M.Xstar)] at h
  have e := congrArg (M.bar a) h
  rw [map_sub,map_smul,map_neg,stress_b_square,neg_zero,smul_zero] at e
  exact sub_eq_zero.mp e

theorem charge_diagonal (i k a b : Fin 2) :
    chargedCurrent M k a i b - chargedCurrent M k b i a =
      spinEps a b • M.Q i (M.Q k M.X) := by
  have hh : M.Q i (M.Q k M.X) + M.Q k (M.Q i M.X) = 0 := M.fields.QQ i k M.X
  linear_combination (norm := module) -stress_right M i k a b - spinEps a b • hh

theorem stress_curl (i k a b : Fin 2) :
    M.deriv k b (chargedCurrent M i a i a) -
    M.deriv k a (chargedCurrent M i b i a) -
    M.deriv i b (chargedCurrent M i a k a) +
    M.deriv i a (chargedCurrent M i b k a) +
    M.deriv i a (chargedCurrent M k a i b - chargedCurrent M k b i a) = 0 := by
  have h : M.Q k (M.bar a (M.bar b (M.J i a))) - M.Q i (M.bar a (M.bar b (M.J k a))) =
      (2:ℂ) • (M.deriv k a (M.bar b (M.J i a)) - M.deriv k b (M.bar a (M.J i a))) -
      (2:ℂ) • (M.deriv i a (M.bar b (M.J k a)) - M.deriv i b (M.bar a (M.J k a))) := by
    rw [charge_through_pair,charge_through_pair,charge_pair_swap M i k a b]
    abel
  have e := congrArg (M.Q i) h
  rw [map_sub,stress_q_square,sub_zero,stress_second] at e
  simp only [map_sub,map_smul,stress_q_deriv] at e
  rw [charge_diagonal,map_smul]
  unfold chargedCurrent
  linear_combination (norm := module) (1/2:ℂ) • e

def mixedSum (i a k b : Fin 2) :=
  (chargedCurrent M k b i a - M.deriv k b (M.J i a)) +
    (chargedCurrent M i a k b - M.deriv i a (M.J k b))

theorem stress_balance (i k a b : Fin 2) :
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

theorem fz_unshifted (κ : ℝ) (i a k b : Fin 2) :
    currentStress M κ (i,a) (k,b) =
      (2 * Complex.I * κ)⁻¹ • mixedSum M i a k b := by
  rfl

theorem fz_balance (κ : ℝ) (i k a b : Fin 2) :
    let S := currentStress M κ
    M.deriv k b (S (i,a) (i,a)) - M.deriv k a (S (i,a) (i,b)) -
    M.deriv i b (S (i,a) (k,a)) - M.deriv i a (S (i,a) (k,b)) +
      (2:ℂ) • M.deriv i a (S (i,b) (k,a)) = 0 := by
  dsimp only
  simp only [fz_unshifted,map_smul]
  linear_combination (norm := module) (2 * Complex.I * κ)⁻¹ • stress_balance M i k a b

#print axioms XuGap.NativeSchwartz.charge_through_pair
#print axioms XuGap.NativeSchwartz.charge_pair_swap
#print axioms XuGap.NativeSchwartz.charge_diagonal
#print axioms XuGap.NativeSchwartz.stress_curl
#print axioms XuGap.NativeSchwartz.mixedSum
#print axioms XuGap.NativeSchwartz.stress_balance
#print axioms XuGap.NativeSchwartz.fz_unshifted
#print axioms XuGap.NativeSchwartz.fz_balance
end XuGap.NativeSchwartz
