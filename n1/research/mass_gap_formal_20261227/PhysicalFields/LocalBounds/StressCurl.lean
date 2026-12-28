import LocalBounds.StressCurrent
/-! Move an undotted charge through the two dotted actions, then apply the
conjugate FZ constraint on the opposite row. This gives a divergence
identity before taking any trace or testing against a compact function. -/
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

theorem Compose.charge_through_pair (k a b : Fin 2) (x : V) :
    M.Q k (M.bar a (M.bar b x)) =
      (2:ℂ) • (M.deriv k a (M.bar b x) - M.deriv k b (M.bar a x)) +
        M.bar a (M.bar b (M.Q k x)) := by
  have h := congrArg (M.bar a) (M.mixed k b x)
  rw [map_add,map_smul,stress_b_deriv] at h
  linear_combination (norm := module) M.mixed k a (M.bar b x) - h

theorem Compose.charge_pair_swap (i k a b : Fin 2) :
    M.bar a (M.bar b (M.Q k (M.J i a))) = M.bar a (M.bar b (M.Q i (M.J k a))) := by
  have h := congrArg (M.bar b) (stress_conjugate M i k a)
  rw [map_sub,map_smul,eq_neg_of_add_eq_zero_left (stress_b_pair M b a M.Xstar)] at h
  have e := congrArg (M.bar a) h
  rw [map_sub,map_smul,map_neg,stress_b_square,neg_zero,smul_zero] at e
  exact sub_eq_zero.mp e

theorem Compose.charge_diagonal (i k a b : Fin 2) :
    chargedCurrent M k a i b - chargedCurrent M k b i a =
      D1.eps a b • M.Q i (M.Q k M.X) := by
  have hh : M.Q i (M.Q k M.X) + M.Q k (M.Q i M.X) = 0 := M.fields.QQ i k M.X
  linear_combination (norm := module) -stress_right M i k a b - D1.eps a b • hh

theorem Compose.stress_curl (i k a b : Fin 2) :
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

#print axioms XuGap.Compose.charge_through_pair
#print axioms XuGap.Compose.charge_pair_swap
#print axioms XuGap.Compose.charge_diagonal
#print axioms XuGap.Compose.stress_curl
end XuGap
