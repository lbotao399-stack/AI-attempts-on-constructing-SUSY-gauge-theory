-- SPDX-License-Identifier: Apache-2.0
import OctoberPhaseRatio

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open MeasureTheory Filter OS OS.Ground
open scoped Topology BigOperators InnerProductSpace
variable {G : Gauge} {L : Register G} {S : Table L} {V : Chamber S timeAxis}
    (P : Spread V) {R : P.Resolution}

/-- On the original compact character space the best simultaneous fit
to the prescribed word values is attained and is a limit of unselected moments. -/
theorem joint_phase_error [Nonempty R.X] (h : R.Out) {k : ℕ}
    (w : Fin k → P.algebra) (z : Fin k → ℂ) {l : ℝ} (hl : 0 < l)
    (cap : ∀ i, (∑ j, ‖R.character i (w j) - z j‖^2) < l) :
    let b : P.algebra := 1 - (l : ℂ)⁻¹ • ∑ j, star (w j - z j • 1) * (w j - z j • 1)
    let Z (n : ℕ) := ∫ i, ‖R.character i b‖^n ∂R.μ
    ∃ x : R.X, (∀ i, (∑ j, ‖R.character x (w j) - z j‖^2) ≤
        ∑ j, ‖R.character i (w j) - z j‖^2) ∧
      Tendsto (fun n : ℕ => l*(1 - Z (n+1)/Z n)) atTop
        (𝓝 (∑ j, ‖R.character x (w j) - z j‖^2)) := by
  intro b Z
  let D (i : R.X) := ∑ j, ‖R.character i (w j) - z j‖^2
  have hc : Continuous D := by
    apply continuous_finsetSum
    exact fun j _ => (((h.weak (w j)).sub continuous_const).norm.pow 2)
  obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  obtain ⟨y, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hval (i : R.X) : ‖R.character i b‖ = 1-D i/l := by
    rw [character_distance P w z i l, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by rw [mul_comm l⁻¹]; exact sub_nonneg.mpr ((div_le_one hl).mpr (cap i).le))]
    ring
  have small : 0 < 1-D y/l := sub_pos.mpr ((div_lt_one hl).mpr (cap y))
  have lo (i : R.X) : 1-D y/l ≤ ‖R.character i b‖ := by
    rw [hval]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (hmax (Set.mem_univ i)) hl.le) _
  have hi (i : R.X) : ‖R.character i b‖ ≤ ‖R.character x b‖ := by
    rw [hval, hval]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (hmin (Set.mem_univ i)) hl.le) _
  refine ⟨x, fun i => hmin (Set.mem_univ i), ?_⟩
  have result := (tendsto_const_nhds (x:=l)).mul
    (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (phase_moment_ratio P h b x small lo hi))
  rw [hval x, show l*(1-(1-D x/l))=D x by field_simp; ring] at result
  exact result
end YM.OctoberReview
#print axioms YM.OctoberReview.joint_phase_error
