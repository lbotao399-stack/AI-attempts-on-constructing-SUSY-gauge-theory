import XuGap.Shrinking

/-!
# From translated compressions and strong spectral exhaustion

Keep only the time derivative of the two bounded translation groups.
A compactly smeared Ward identity tested on vectors and finite energy
intervals supplies the sum in SmearedWard.
-/

noncomputable section

open Filter Topology

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem block_norm (P D Q : H →L[ℂ] H) (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) :
    ‖P * D * Q‖ ≤ ‖D‖ := by
  have h := (norm_mul_le P D).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg D))
  rw [one_mul] at h
  simpa only [mul_one] using (norm_mul_le (P * D) Q).trans
    (mul_le_mul h hq (norm_nonneg Q) (norm_nonneg D))

set_option synthInstance.maxHeartbeats 90000 in
/-- The left and right time factors have opposite infinitesimal generators. -/
theorem translated_compression {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : X) (P Q : X → H →L[ℂ] H) (D A B : H →L[ℂ] H)
    {R M a b h : ℝ} (hd : ‖D‖ ≤ M) (hp : ∀ x, ‖P x‖ ≤ 1) (hq : ∀ x, ‖Q x‖ ≤ 1)
    (cp : Continuous P) (cq : Continuous Q)
    (dp : ∀ x, HasLineDerivAt ℝ P ((Complex.I * (R:ℂ)) • (A * P x)) x v)
    (dq : ∀ x, HasLineDerivAt ℝ Q (-(Complex.I * (R:ℂ)) • (Q x * B)) x v)
    (ha : ∀ w, a * ‖w‖ ≤ ‖A w‖) (hb : ‖B‖ ≤ b) (hg : h ≤ a - b) :
    TranslatedBlock v R M h (fun x => P x * D * Q x) := by
  refine ⟨(cp.mul continuous_const).mul cq,
    fun x => (block_norm (P x) D (Q x) (hp x) (hq x)).trans hd,
    A,B,a,b,ha,hb,hg,?_⟩
  intro x
  have hl := dp x
  have hr := dq x
  unfold HasLineDerivAt at hl hr ⊢
  have hdif := (hl.mul_const D).mul hr
  change HasDerivAt (fun t : ℝ => P (x + t • v) * D * Q (x + t • v)) ((Complex.I * (R:ℂ)) •
    (A * (P x * D * Q x) - P x * D * Q x * B)) _
  refine HasDerivAt.congr_deriv hdif ?_
  simp only [zero_smul, add_zero, smul_mul_assoc, mul_smul_comm, neg_smul,
    sub_eq_add_neg, mul_assoc, mul_neg, smul_add, smul_neg]

variable [CompleteSpace H]

end XuGap
