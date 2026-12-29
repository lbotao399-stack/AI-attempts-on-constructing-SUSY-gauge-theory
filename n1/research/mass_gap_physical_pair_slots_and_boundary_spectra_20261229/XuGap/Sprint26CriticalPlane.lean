import XuGap.Sprint26FourZero

/-!
# Exact loss at the critical angle

This is an algebraic construction on the same occupied space. It asserts
no realization of this particular displacement by a physical gauge history.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {P H W : Submodule ℂ E} {c s : ℝ}

/-- A tilt on the compressed extremal plane W. -/
def critical (W : Submodule ℂ E) (s : ℝ) : E →ₗ[ℂ] E :=
  (((s^2)⁻¹ : ℝ) : ℂ) • pr W

theorem extremal_norms (hc : 0 < c) (hs : 0 < s) (cs : c^2 + s^2 = 1)
    (eig : ∀ w ∈ W, pr W (pr H w) = ((s^2 : ℝ) : ℂ) • w)
    (w : E) (hw : w ∈ W) :
    ‖pr H w‖ = s * ‖w‖ ∧ ‖pr Hᗮ w‖ = c * ‖w‖ := by
  have h := pr_symm W (pr H w) w
  rw [pr_self hw, eig w hw] at h
  have a : ‖pr H w‖^2 = s^2 * ‖w‖^2 := by
    rw [← pr_inner, ← h, inner_smul_left, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _))).mp
    rwa [mul_pow]
  · apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp
    rw [mul_pow]
    linarith only [a, pr_sq H w, congrArg (fun r : ℝ => r * ‖w‖^2) cs]

theorem critical_slope (hc : 0 < c) (hs : 0 < s) (cs : c^2 + s^2 = 1)
    (eig : ∀ w ∈ W, pr W (pr H w) = ((s^2 : ℝ) : ℂ) • w) :
    ∀ x ∈ H, ‖displacement H (critical W s) x‖ ≤ c/s * ‖x‖ := by
  have hi : ∀ w ∈ W, ‖pr H w‖ ≤ s * ‖w‖ :=
    fun w hw => (extremal_norms hc hs cs eig w hw).1.le
  intro x hx
  have a := reverse_ceiling hs.le hi x hx
  have e := (extremal_norms hc hs cs eig _ (pr_mem W x)).2
  change ‖pr Hᗮ ((((s^2)⁻¹ : ℝ) : ℂ) • pr W (pr H x))‖ ≤ _
  rw [pr_self hx, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (s^2)⁻¹), e]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a hc.le)
    (by positivity : 0 ≤ (s^2)⁻¹)).trans_eq ?_
  field_simp
  ring

/-- Precisely W becomes the new minus kernel. Subtract the W component
from any new minus vector and use the old full opposite floor. -/
theorem critical_minus (hc : 0 < c) (hs : 0 < s)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Hᗮ w‖)
    (minus : W ≤ Pᗮ)
    (eig : ∀ w ∈ W, pr W (pr H w) = ((s^2 : ℝ) : ℂ) • w) :
    graph H (displacement H (critical W s)) ⊓ Pᗮ = W := by
  let G := critical W s
  obtain ⟨off, supp⟩ := displacement_constraints H G
  apply le_antisymm
  · rintro y ⟨hy, hp⟩
    obtain ⟨x, hx, rfl⟩ := (graph_mem_iff supp _).mp hy
    have hG : G (pr H x) ∈ W := W.smul_mem _ (pr_mem W _)
    have e := hm _ (Pᗮ.sub_mem hp (minus hG))
    rw [map_sub, (graph_pr off hx).2] at e
    have q : displacement H G x = pr Hᗮ (G (pr H x)) := rfl
    rw [q, sub_self, norm_zero] at e
    have z := sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right e hc))
    exact z.symm ▸ hG
  · intro w hw
    refine ⟨(graph_mem_iff supp _).mpr ⟨pr H w, pr_mem _ _, ?_⟩, minus hw⟩
    have u : G (pr H w) = w := by
      change (((s^2)⁻¹ : ℝ) : ℂ) • pr W (pr H w) = w
      rw [eig w hw, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
        Complex.ofReal_one, one_smul]
    rw [supp]
    change pr H w + pr Hᗮ (G (pr H w)) = w
    rw [u, pr_split]

/-- At equality in the angle budget a minimizing two-plane produces
exactly six/two with the same index, and attains the chord c on W. -/
theorem critical_six_two (hc : 0 < c) (hs : 0 < s) (cs : c^2 + s^2 = 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Hᗮ w‖)
    (rank : finrank ℂ H + 4 = finrank ℂ P)
    (minus : W ≤ Pᗮ) (two : finrank ℂ W = 2)
    (eig : ∀ w ∈ W, pr W (pr H w) = ((s^2 : ℝ) : ℂ) • w) :
    let F := graph H (displacement H (critical W s))
    finrank ℂ F = finrank ℂ H ∧ finrank ℂ ↥(Fᗮ ⊓ P) = 6 ∧ F ⊓ Pᗮ = W ∧
    (∀ x : E, ‖pr F x - pr H x‖ ≤ c * ‖x‖) ∧
    (∀ w ∈ W, ‖pr F w - pr H w‖ = c * ‖w‖) := by
  obtain ⟨a, b⟩ := displacement_constraints H (critical W s)
  have m := graph_rank a b
  have k := critical_minus hc hs hm minus eig
  have e := signed_index P (graph H (displacement H (critical W s)))
  rw [m, k, two] at e
  have td : s^2 + (c/s*s)^2 = 1 := by rw [div_mul_cancel₀ _ hs.ne', add_comm, cs]
  have h := (graph_chord_iff a b (div_nonneg hc.le hs.le) hs td).mpr (critical_slope hc hs cs eig)
  rw [div_mul_cancel₀ _ hs.ne'] at h
  refine ⟨m, by omega, k, h, fun w hw => ?_⟩
  have u := (show w ∈ graph H (displacement H (critical W s)) ⊓ Pᗮ from k.symm ▸ hw).1
  rw [pr_self u, ← pr_other]
  exact (extremal_norms hc hs cs eig w hw).2

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.critical
#print axioms XuGap.Sprint26.extremal_norms
#print axioms XuGap.Sprint26.critical_slope
#print axioms XuGap.Sprint26.critical_minus
#print axioms XuGap.Sprint26.critical_six_two
