import SectorGap.SymmetricLog

/-!
# Two-sided Harnack control with an off-center witness

After the common zeros are removed, the first witness is at radius
at most 1/8. The upper estimate is needed on the whole disk of radius
1/2. We use Schwarz on radius 2/3 as in Recon.Moment.harnack.
The reverse bound at the witness is essential.
-/

noncomputable section
open Metric Set Recon.Moment
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid

theorem reverse_triangle (z : ℂ) (m : ℝ) (p : 0 ≤ z.re) :
    ‖z + m‖ ≤ ‖z - m‖ + 2 * z.re := by
  have e : z + m = -conj (z - m) + ((2 * z.re : ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [e]
  apply le_trans (norm_add_le _ _)
  rw [norm_neg,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem schwarz {F : ℂ → ℂ} {M : ℝ}
    (h : DifferentiableOn ℂ F (ball 0 (2/3))) (p : ∀ w ∈ ball (0:ℂ) (2/3), 0 < (F w).re)
    (e : F 0 = M) (m : 0 < M) {z : ℂ} (hz : ‖z‖ < 2/3) :
    ‖F z - M‖ ≤ (1 / (2/3) * ‖z‖) * ‖F z + M‖ := by
  have n {w : ℂ} (hw : w ∈ ball (0:ℂ) (2/3)) : F w + M ≠ 0 := fun k => by
    have := congrArg Complex.re k
    simp at this
    linarith [p w hw]
  let φ (w : ℂ) := (F w - M) / (F w + M)
  have zero : φ 0 = 0 := by simp [φ,e]
  have b : z ∈ ball (0:ℂ) (2/3) := mem_ball_zero_iff.mpr hz
  have bound := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := φ) (R₂ := 1)
    ((h.sub_const _).div (h.add_const _) fun _ hw => n hw)
    (fun w hw => by
      rw [zero,mem_ball_zero_iff,norm_div,div_lt_one (norm_pos_iff.mpr (n hw))]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp
      nlinarith [mul_pos (p w hw) m]) b
  rw [zero,dist_zero_right,dist_zero_right,norm_div] at bound
  exact (div_le_iff₀ (norm_pos_iff.mpr (n b))).mp bound

theorem two_sided {F : ℂ → ℂ} {M : ℝ}
    (h : DifferentiableOn ℂ F (ball 0 (2/3))) (p : ∀ w ∈ ball (0:ℂ) (2/3), 0 < (F w).re)
    (e : F 0 = M) (m : 0 < M) {x z : ℂ} (hx : ‖x‖ ≤ 1/8) (hz : ‖z‖ ≤ 1/2) :
    13 * (F z).re ≤ 133 * (F x).re := by
  have cx : ‖F x - M‖ ≤ 3/16 * ‖F x + M‖ :=
    (schwarz h p e m (by linarith : ‖x‖ < 2/3)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have cz : ‖F z - M‖ ≤ 3/4 * ‖F z + M‖ :=
    (schwarz h p e m (by linarith : ‖z‖ < 2/3)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have u := reverse_triangle (F x) M (p x (mem_ball_zero_iff.mpr (by linarith))).le
  have v := Complex.re_le_norm ((M:ℂ) - F x)
  rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at v
  have y := norm_sub_norm_le (F z) M
  have w := norm_add_le (F z) M
  rw [Complex.norm_real,Real.norm_of_nonneg m.le] at y w
  linarith [Complex.re_le_norm (F z)]

/-- The zero-free factor is not required to be real on the real axis. -/
theorem wide {g : ℂ → ℂ} (s : Schur g)
    (n : ∀ z ∈ ball (0:ℂ) (2/3), g z ≠ 0)
    {x z : ℂ} (hx : ‖x‖ ≤ 1/8) (hz : ‖z‖ ≤ 1/2) :
    -Real.log ‖g z‖ ≤ (133/13) * -Real.log ‖g x‖ := by
  have sub : ball (0:ℂ) (2/3) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  obtain ⟨L,d,e⟩ := SymmetricLog.lift (by norm_num : (0:ℝ) < 2/3) (s.1.mono sub) n
  have eq (w : ℂ) (hw : w ∈ ball (0:ℂ) (2/3)) : (L w).re = Real.log ‖g w‖ := by
    rw [← e w hw,Real.log_exp]
  have neg (w : ℂ) (hw : w ∈ ball (0:ℂ) (2/3)) : (L w).re ≤ 0 := by
    rw [eq w hw]
    exact Real.log_nonpos (norm_nonneg _) (s.2 w (sub hw))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let M := ε/10 - (L 0).re
  let F (w : ℂ) := (M:ℂ) - (L w - L 0)
  have r (w : ℂ) : (F w).re = ε/10 - (L w).re := by
    simp only [F,Complex.sub_re,Complex.ofReal_re,M]
    ring
  have b : 0 < M := by unfold M; linarith [neg 0 (by simp)]
  have p (w : ℂ) (hw : w ∈ ball (0:ℂ) (2/3)) : 0 < (F w).re := by
    rw [r]; linarith [neg w hw]
  have h := two_sided ((d.sub_const _).const_sub _) p (by simp [F]) b hx hz
  rw [r,r,eq x (mem_ball_zero_iff.mpr (by linarith)),eq z (mem_ball_zero_iff.mpr (by linarith))] at h
  linarith

end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.reverse_triangle
#print axioms SectorGap.ZeroGrid.schwarz
#print axioms SectorGap.ZeroGrid.two_sided
#print axioms SectorGap.ZeroGrid.wide
