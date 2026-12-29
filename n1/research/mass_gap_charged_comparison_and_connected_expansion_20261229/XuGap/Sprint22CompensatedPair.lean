import XuGap.Sprint22TwoMarkCluster
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The common compensated denominator. Keep the half in
ActualU03PartitionSelection948.eventual_depth_lower. With the same M as
in the ket bound this leaves exactly the majorant 2 exp(b V). -/
noncomputable section
namespace XuGap.Sprint22
open Real Finset MeasureTheory
open scoped InnerProductSpace

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A pure scalar is paired against the same integrated vacuum.
This identity never divides by a pointwise pairing. -/
theorem split_pair (ν : Measure X) (u v : X → ℂ) (S : ℂ)
    (hu : Integrable u ν) (hv : Integrable v ν) (hne : (∫ x, u x ∂ν) ≠ 0) :
    (∫ x, S * u x + v x ∂ν) / (∫ x, u x ∂ν) =
      S + (∫ x, v x ∂ν) / (∫ x, u x ∂ν) := by
  rw [integral_add (hu.const_mul S) hv, integral_const_mul, add_div, mul_div_cancel_right₀ S hne]

theorem compensated_operator {M b V P ε : ℝ} (ν : Measure X) [IsProbabilityMeasure ν]
    (Ω : H) (ket : X → H) (act : X → H → H) (hΩ : ‖Ω‖ = 1)
    (hP : 0 ≤ P) (hε : 0 ≤ ε) (hket : ∀ᵐ x ∂ν, ‖ket x‖ ≤ exp (M * V))
    (hop : ∀ᵐ x ∂ν, ∀ v, ‖act x v‖ ≤ P * ε * ‖v‖)
    (hD : exp ((M - b) * V) / 2 ≤ ‖∫ x, ⟪Ω, ket x⟫_ℂ ∂ν‖) :
    ‖(∫ x, ⟪Ω, act x (ket x)⟫_ℂ ∂ν) / (∫ x, ⟪Ω, ket x⟫_ℂ ∂ν)‖ ≤
      2 * P * ε * exp (b * V) := by
  have he : ∀ᵐ x ∂ν, ‖⟪Ω, act x (ket x)⟫_ℂ‖ ≤ P * ε * exp (M * V) := by
    filter_upwards [hket, hop] with x hk ho
    refine (norm_inner_le_norm (𝕜 := ℂ) Ω _).trans ?_
    rw [hΩ, one_mul]
    exact (ho _).trans (mul_le_mul_of_nonneg_left hk (mul_nonneg hP hε))
  have hu : ‖∫ x, ⟪Ω, act x (ket x)⟫_ℂ ∂ν‖ ≤ P * ε * exp (M * V) := by
    simpa [Measure.real] using norm_integral_le_of_norm_le_const he
  have hpos : 0 < exp ((M - b) * V) / 2 := by positivity
  rw [norm_div, div_le_iff₀ (hpos.trans_le hD)]
  calc
    _ ≤ _ := hu
    _ = 2 * P * ε * exp (b * V) * (exp ((M - b) * V) / 2) := by
      rw [show M * V = b * V + (M - b) * V by ring, exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The scalar term uses the separated physical period estimate directly.
All variables are in common compensated units. The equality identifying
this integral with a marked regulator numerator remains a physical input. -/
theorem normalized_period_pair {d m L B C : ℕ} [NeZero d] [NeZero m] [NeZero L]
    {δ μ G ε P M b : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hμ : 1 < μ) (hG : 0 ≤ G)
    (hε : 0 ≤ ε) (S : Finset ℕ) (scalar : ℕ → ℂ)
    (h : ∀ s ∈ S, ∃ F : Layer (d * (m * L ^ s)) (m * L ^ s) B C (ε * G ^ s) 1,
      ‖scalar s‖ ≤ F.total ∧ ∀ o n, F.fee o n ≠ 0 → Bridge (m * L ^ s) C n δ (μ ^ s) o)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ω : H) (ket : X → H) (act : X → H → H)
    (hΩ : ‖Ω‖ = 1) (hP : 0 ≤ P)
    (hu : Integrable (fun x => ⟪Ω, ket x⟫_ℂ) ν)
    (hv : Integrable (fun x => ⟪Ω, act x (ket x)⟫_ℂ) ν)
    (hket : ∀ᵐ x ∂ν, ‖ket x‖ ≤ exp (M * ((d : ℝ) * m) ^ 4))
    (hop : ∀ᵐ x ∂ν, ∀ v, ‖act x v‖ ≤ P * ε * ‖v‖)
    (hD : exp ((M - b) * ((d : ℝ) * m) ^ 4) / 2 ≤ ‖∫ x, ⟪Ω, ket x⟫_ℂ ∂ν‖) :
    ‖(∫ x, (∑ s ∈ S, scalar s) * ⟪Ω, ket x⟫_ℂ + ⟪Ω, act x (ket x)⟫_ℂ ∂ν) /
      (∫ x, ⟪Ω, ket x⟫_ℂ ∂ν)‖ ≤
      (clusterPrice B C m L δ μ G + 2 * P * exp (b * ((d : ℝ) * m) ^ 4)) * ε := by
  have hn : (∫ x, ⟪Ω, ket x⟫_ℂ ∂ν) ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by positivity) hD)
  rw [split_pair ν _ _ _ hu hv hn]
  refine (norm_add_le _ _).trans ?_
  have hs := (norm_sum_le S scalar).trans
    (two_mark_period_sum hC hδ hμ hG hε S (fun s => ‖scalar s‖) h)
  refine (add_le_add hs (compensated_operator ν Ω ket act hΩ hP hε hket hop hD)).trans_eq ?_
  ring

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.split_pair
#print axioms XuGap.Sprint22.compensated_operator
#print axioms XuGap.Sprint22.normalized_period_pair
