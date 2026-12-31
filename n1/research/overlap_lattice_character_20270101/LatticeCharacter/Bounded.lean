import LatticeCharacter.Curve

/-! Constancy on the whole complex line from boundedness along the natural parameters. -/

noncomputable section

open Filter Topology Set Function
open Polynomial
namespace LatticeCharacter

theorem Curve.scalar {g : ℂ → ℂ} (h : Curve g) :
    ∃ p : ℂ[X], ∀ z : ℂ, g z = Polynomial.eval z p := by
  induction h with
  | fixed a => exact ⟨C a,fun z => (eval_C ..).symm⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p + q,fun z => by simp only [eval_add,hp,hq]⟩
  | scale _ ha =>
    obtain ⟨p,hp⟩ := ha
    exact ⟨X * p,fun z => by simp only [eval_mul,eval_X,hp,smul_eq_mul]⟩

theorem Curve.scalar_const {g : ℂ → ℂ} (h : Curve g) {M : ℝ}
    (b : ∀ n : ℕ, ‖g n‖ ≤ M) (z : ℂ) : g z = g 0 := by
  obtain ⟨p,hp⟩ := h.scalar
  have d : p.degree ≤ 0 := by
    by_contra! hpos
    have ht : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
      simpa only [Complex.norm_natCast] using
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    obtain ⟨n,hn⟩ := ((p.tendsto_norm_atTop hpos ht).eventually_gt_atTop M).exists
    exact (not_lt.mpr (b n)) (by rw [hp]; exact hn)
  rw [hp,hp,eq_C_of_degree_le_zero d,eval_C,eval_C]

theorem Curve.rigid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : ℂ → H} (h : Curve g) {M : ℝ} (b : ∀ n : ℕ, ‖g n‖ ≤ M) (z : ℂ) :
    g z = g 0 := by
  apply ext_inner_left ℂ
  intro w
  exact (h.linear (innerSL ℂ w).toLinearMap).scalar_const (M := ‖w‖ * M)
    (fun n => (norm_inner_le_norm (𝕜 := ℂ) w (g n)).trans
      (mul_le_mul_of_nonneg_left (b n) (norm_nonneg _))) z

end LatticeCharacter

#print axioms LatticeCharacter.Curve.scalar
#print axioms LatticeCharacter.Curve.scalar_const
#print axioms LatticeCharacter.Curve.rigid
