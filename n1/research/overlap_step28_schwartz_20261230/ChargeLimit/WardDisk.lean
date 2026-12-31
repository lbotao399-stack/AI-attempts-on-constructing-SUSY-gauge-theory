import ChargeLimit.WardNodes
import ChargeLimit.WardTwist

/-! Multiply the rotated equation by the holomorphic chart. The
temporal pole disappears and the endpoint gives equal weights
for all four Lorentz directions. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
variable (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field) (u : Input (k+1))

def diskResponse (T : QuantumTheory) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ μ, ∑ b, (C μ α b * factorAt (u.scale m) μ z) *
    diskTerm T (append l b) u (Fin.last k) μ m z

theorem response_holomorphic (W : IsWightman T) (m : ℕ) :
    DifferentiableOn ℂ (diskResponse C α l u T m) disk := by
  unfold diskResponse
  apply DifferentiableOn.fun_sum
  intro μ _
  apply DifferentiableOn.fun_sum
  intro b _
  have hd : DifferentiableOn ℂ (factorAt (u.scale m) μ) disk := by
    unfold factorAt
    by_cases h : μ = 3
    · simp only [if_pos h]
      exact differentiableOn_const _
    simp only [if_neg h]
    exact chart_diff _
  exact (hd.const_mul _).mul (term_holomorphic W _ _ _ _ _)

theorem response_node (T : QuantumTheory) (m n : ℕ) :
    diskResponse C α l u T m (node n) =
      chart (u.scale m) (node n) * (u.phase / factor l) *
        divergenceTest (sector T) (wickRows C) α l (u.probe m n) := by
  simp only [diskResponse,divergenceTest,Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  change _ = _ * (wickRows C μ α b * T.schwinger (append l b)
    (diff (axis (Fin.last k) μ) (u.probe m n)))
  rw [sample_diff,wickRows,factor_append,← node_axis u m n μ]
  have ht := time_ne b
  have hp := u.phase_ne
  have hf := factor_ne l
  field_simp

end ChargeLimit.LatticeWard
