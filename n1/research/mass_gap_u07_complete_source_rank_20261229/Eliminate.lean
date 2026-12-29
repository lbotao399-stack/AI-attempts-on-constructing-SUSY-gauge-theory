import VacuumRank.Diagonal

/-! Pointwise elimination of the sample-dependent projections.
The first-moment bound only needs an entrywise majorant. -/

namespace VacuumRank

open Matrix Finset
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

theorem loss_le (Z W : Matrix α α ℂ) {e : ℝ} (he : ∀ i j, ‖(Z-W) i j‖ ≤ e) :
    loss Z W ≤ (Fintype.card α : ℝ)^2 * e := by
  have hb (i : α) : ‖colVec Z i - colVec W i‖ ≤ ∑ _ : α, e := by
    rw [EuclideanSpace.norm_eq]
    refine le_trans ?_ (Finset.sum_le_sum (s := univ) (f := fun j => ‖(Z-W) j i‖)
      (g := fun _ => e) fun j _ => he j i)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [PiLp.sub_apply, colVec, entry, Matrix.sub_apply]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
  have hd := Finset.sum_le_sum (s := univ) (fun i _ => hb i)
  simpa only [loss, sum_const, card_univ, nsmul_eq_mul, sq, mul_assoc] using hd

/-- Matrix trace test with an arbitrary reference number, a general
rank allowance and a majorant on the column loss. -/
theorem localized_trace (Z W : Matrix α α ℂ) (μ : ℂ) {r : ℕ} {e : ℝ}
    (hr : W.rank ≤ r) (he : loss Z W ≤ e) :
    ‖μ‖^2 / 2 ≤ ‖Z.trace-μ‖^2 + ((r:ℝ)+1) * mass Z + ‖μ‖ * e := by
  have hc : 0 < (r:ℝ)+1 := by positivity
  have h := trace_price Z W (u := ‖μ‖ / (2*((r:ℝ)+1))) (by positivity)
  have hwr : (W.rank:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hr.trans (Nat.le_succ _)
  have ht := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwr (sq_nonneg _)))
  have h1 : ‖μ‖ * (‖Z.trace‖ - loss Z W) ≤ ((r:ℝ)+1) * mass Z + ‖μ‖^2 / 4 := by
    have hh := mul_le_mul_of_nonneg_left ht hc.le
    convert hh using 1 <;> field_simp <;> ring
  have h2 := norm_sub_norm_le μ Z.trace
  rw [norm_sub_rev] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg μ)
  have h4 := mul_le_mul_of_nonneg_left he (norm_nonneg μ)
  nlinarith [sq_nonneg (‖μ‖/2-‖Z.trace-μ‖)]

variable [DecidableEq ι]

/-- A measurable upper envelope on the displayed residual suffices.
No measurable choice of the two output projections enters this conclusion. -/
theorem conditioned_trace (F G : Matrix α ι ℂ) (E K T C : Matrix ι ι ℂ)
    (Z : Matrix α α ℂ) (hz : Z = F * T * C * Gᵀ) {h r : ℕ}
    (hr : (K-T).rank ≤ h) (he : E.rank ≤ r) (μ : ℂ) {δ : ℝ}
    (hd : ∀ P Q : Matrix α α ℂ, (∀ i j, ‖P i j‖ ≤ 1) → (∀ i j, ‖Q i j‖ ≤ 1) →
        P * F * K = P * F * T → Q * G * K = Q * G * T →
        ∀ i j : α, ‖((P*F) * (1-E : Matrix ι ι ℂ) * K * C * (Q*G)ᵀ : Matrix α α ℂ) i j‖ ≤ δ) :
    ‖μ‖^2 / 2 ≤ ‖Z.trace-μ‖^2 + (((2*h+r : ℕ):ℝ)+1) * mass Z +
      ‖μ‖ * ((Fintype.card α:ℝ)^2 * δ) := by
  obtain ⟨P,Q,W,hP,hQ,hPF,hQG,hrW,herr⟩ := rank_allowance F G E K T C Z hz hr
  refine localized_trace Z W μ (hrW.trans (Nat.add_le_add_left he _)) (loss_le Z W ?_)
  rw [herr]
  exact hd P Q hP hQ hPF hQG

end VacuumRank

#print axioms VacuumRank.loss_le
#print axioms VacuumRank.localized_trace
#print axioms VacuumRank.conditioned_trace
