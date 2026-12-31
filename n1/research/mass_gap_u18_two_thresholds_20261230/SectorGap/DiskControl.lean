import SectorGap.Multiplier

/-!
# Transport a disk bound from one witness

The two holomorphic functions have a common upper bound on the
whole open disk. The first function has one witness in the inner
eighth. The witness may move with the finite lattice.
-/

noncomputable section
open Metric Set Recon.Moment
namespace SectorGap.Multiplier

theorem shared {R M A V : ℝ} (pos : 0 < R) {f g h : ℂ → ℂ}
    (df : DifferentiableOn ℂ f (ball 0 R)) (dg : DifferentiableOn ℂ g (ball 0 (7*R/8)))
    (dh : DifferentiableOn ℂ h (ball 0 (7*R/8)))
    (eq : ∀ z ∈ ball (0 : ℂ) (7*R/8), g z = h z * f z)
    (bf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ Real.exp (M * V))
    (bg : ∀ z ∈ ball (0 : ℂ) (7*R/8), ‖g z‖ ≤ Real.exp (M * V))
    (witness : ∃ y : ℝ, |y| ≤ R / 8 ∧ Real.exp (-(A * V)) ≤ ‖f y‖)
    {z : ℂ} (hz : ‖z‖ ≤ R / 8) :
    ‖h z‖ ≤ Real.exp (3 * (M + A) * V) := by
  obtain ⟨y,hy,by₀⟩ := witness
  let ρ := 3 * R / 4
  have p : 0 < ρ := by dsimp [ρ]; positivity
  let w (t : ℂ) : ℂ := y + ρ * t
  have dw : DifferentiableOn ℂ w (ball 0 1) := by unfold w; fun_prop
  have maps : MapsTo w (ball 0 1) (ball 0 (7*R/8)) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    calc ‖w t‖ ≤ ‖(y:ℂ)‖ + ‖(ρ:ℂ) * t‖ := norm_add_le _ _
      _ = |y| + ρ * ‖t‖ := by rw [norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_of_nonneg p.le]
      _ < R / 8 + ρ * 1 := add_lt_add_of_le_of_lt hy (mul_lt_mul_of_pos_left ht p)
      _ = 7*R/8 := by unfold ρ; ring
  let normed (u : ℂ → ℂ) (t : ℂ) := (Real.exp (-(M * V)) : ℂ) * u (w t)
  have magnitude (u : ℂ → ℂ) (t : ℂ) :
      ‖normed u t‖ = Real.exp (-(M * V)) * ‖u (w t)‖ := by
    unfold normed
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have sch (u : ℂ → ℂ) (du : DifferentiableOn ℂ u (ball 0 (7*R/8)))
      (bu : ∀ t ∈ ball (0 : ℂ) (7*R/8), ‖u t‖ ≤ Real.exp (M * V)) : Schur (normed u) := by
    refine ⟨(du.comp dw maps).const_mul _,fun t ht => ?_⟩
    rw [magnitude]
    apply le_trans (mul_le_mul_of_nonneg_left (bu _ (maps ht)) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    simp
  have lower : Real.exp (-((M + A) * V)) ≤ ‖normed f 0‖ := by
    rw [magnitude,show w 0 = y by simp [w],add_mul,neg_add,Real.exp_add]
    exact mul_le_mul_of_nonneg_left by₀ (Real.exp_pos _).le
  have plus := (Real.exp_pos _).trans_le lower
  have lg := Real.log_le_log (Real.exp_pos _) lower
  rw [Real.log_exp] at lg
  let t := (z - y) / (ρ:ℂ)
  have ht : ‖t‖ ≤ 1 / 3 := by
    unfold t
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p]
    apply le_trans (norm_sub_le _ _)
    rw [Complex.norm_real,Real.norm_eq_abs]
    dsimp [ρ]; linarith
  have same (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) :
      normed g u = (h ∘ w) u * normed f u := by
    simp only [normed,Function.comp_apply,eq _ (maps hu)]
    ring
  have incl : ball (0:ℂ) (7*R/8) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have b := control (sch _ (df.mono incl) (fun t ht => bf t (incl ht))) (sch _ dg bg) (dh.comp dw maps) same
    (norm_pos_iff.mp plus) ht
  have x : w t = z := by
    have ne : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
    unfold w t
    field_simp
  rw [Function.comp_apply,x] at b
  exact b.trans (Real.exp_le_exp.mpr (by linarith))

theorem eighth {R M A V : ℝ} (pos : 0 < R) {f g h : ℂ → ℂ}
    (df : DifferentiableOn ℂ f (ball 0 R)) (dg : DifferentiableOn ℂ g (ball 0 R))
    (dh : DifferentiableOn ℂ h (ball 0 R))
    (eq : ∀ z ∈ ball (0 : ℂ) R, g z = h z * f z)
    (bf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ Real.exp (M * V))
    (bg : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ Real.exp (M * V))
    (witness : ∃ y : ℝ, |y| ≤ R / 8 ∧ Real.exp (-(A * V)) ≤ ‖f y‖)
    {z : ℂ} (hz : ‖z‖ ≤ R / 8) :
    ‖h z‖ ≤ Real.exp (3 * (M + A) * V) := by
  have sub : ball (0:ℂ) (7*R/8) ⊆ ball 0 R := ball_subset_ball (by linarith)
  exact shared pos df (dg.mono sub) (dh.mono sub) (fun t ht => eq t (sub ht)) bf
    (fun t ht => bg t (sub ht)) witness hz

end SectorGap.Multiplier

#print axioms SectorGap.Multiplier.shared
#print axioms SectorGap.Multiplier.eighth
