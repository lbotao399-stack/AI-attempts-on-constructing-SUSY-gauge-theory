import D4Bridge.SupportedGap
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Complex polarization of a single diagonal reading for an arbitrary bounded operator, with the factor two in the operator norm. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointSpectrum H} {m : ℕ} {b : ℝ}

theorem numerical_pair (A : H →L[ℂ] H) (h : ∀ u, ‖⟪u,A u⟫_ℂ‖ ≤ b * ‖u‖ ^ 2)
    (x y : H) : ‖⟪x,A y⟫_ℂ‖ ≤ b * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have pair (u v : H) :
      ‖⟪A (u+v),u+v⟫_ℂ - ⟪A (u-v),u-v⟫_ℂ‖ ≤ 2 * (b * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
    have k (w : H) : ‖⟪A w,w⟫_ℂ‖ ≤ b * ‖w‖ ^ 2 := by
      rw [← inner_conj_symm,Complex.norm_conj]
      exact h w
    refine (norm_sub_le _ _).trans ((add_le_add (k _) (k _)).trans ?_)
    rw [← mul_add,sq,sq,parallelogram_law_with_norm ℂ]
    exact le_of_eq (by ring)
  have k := pair x (Complex.I • y)
  rw [norm_smul,Complex.norm_I,one_mul] at k
  rw [← inner_conj_symm,Complex.norm_conj]
  change ‖⟪A.toLinearMap y,x⟫_ℂ‖ ≤ _
  rw [inner_map_polarization,add_sub_assoc,← mul_sub,norm_div]
  simp only [ContinuousLinearMap.coe_coe,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (pair x y) k).trans (le_of_eq (by ring))

theorem numerical_operator (A : H →L[ℂ] H) (hb : 0 ≤ b)
    (h : ∀ u, ‖⟪u,A u⟫_ℂ‖ ≤ b * ‖u‖ ^ 2) : ‖A‖ ≤ 2 * b := by
  apply ball_forms _ (by positivity)
  intro x y hx hy
  refine (numerical_pair A h x y).trans ?_
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hb
  nlinarith [norm_nonneg x,norm_nonneg y]

#print axioms XuGap.NativeSchwartz.numerical_pair
#print axioms XuGap.NativeSchwartz.numerical_operator
end XuGap.NativeSchwartz
