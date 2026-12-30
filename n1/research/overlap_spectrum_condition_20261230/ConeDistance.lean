import ConeMean

/-!
# Converting momentum residuals into Euclidean distance from a mean
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

theorem coordinate_error (p : E4) {r : ℝ} (w : T.U.smooth) (u : ‖(w : T.H)‖ = 1)
    (h : ∀ μ, ‖(T.U.P μ w : T.H) - (p μ : ℂ) • (w : T.H)‖ ≤ r) (μ : Fin 4) :
    ‖(mean T w - p) μ‖ ≤ r := by
  have e := norm_inner_le_norm (𝕜 := ℂ) (w : T.H)
    ((T.U.P μ w : T.H) - (p μ : ℂ) • (w : T.H))
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, u,
    RCLike.ofReal_one, one_pow, mul_one, one_mul, ← mean_real, ← Complex.ofReal_sub,
    Complex.norm_real] at e
  exact e.trans (h μ)

theorem four_bound (x : E4) {r : ℝ} (hr : 0 < r) (h : ∀ μ, ‖x μ‖ ≤ r) :
    ‖x‖ < 3 * r := by
  have i : ‖x‖ ^ 2 ≤ ∑ _ : Fin 4, r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) (h μ) _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at i
  nlinarith [norm_nonneg x]

#print axioms SUSYCone.coordinate_error
#print axioms SUSYCone.four_bound
end SUSYCone
