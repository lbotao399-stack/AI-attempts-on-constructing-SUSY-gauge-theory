-- SPDX-License-Identifier: Apache-2.0
import OctoberPhaseRatio

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
noncomputable section
namespace YM.OctoberReview
open MeasureTheory Filter OS OS.Ground
open scoped Topology BigOperators
variable {G : Gauge} {L : Register G} {S : Table L} {V : Chamber S timeAxis}
    (P : Spread V) {R : P.Resolution}

/-- The support value of every real linear observation is recovered by ratios
of unselected moments. A common positive shift works at every character. -/
theorem directional_reading [Nonempty R.X] (h : R.Out) (w : P.algebra) (l : ℝ)
    (positive : ∀ i, 0 < l + (R.character i w).re) :
    let b := (l : ℂ) • (1 : P.algebra) + (2 : ℂ)⁻¹ • (w + star w)
    let Z (n : ℕ) := ∫ i, ‖R.character i b‖^n ∂R.μ
    ∃ x : R.X, (∀ i, (R.character i w).re ≤ (R.character x w).re) ∧
      Tendsto (fun n : ℕ => Z (n+1) / Z n - l) atTop (𝓝 (R.character x w).re) := by
  intro b Z
  have hc : Continuous (fun i => (R.character i w).re) :=
    Complex.continuous_re.comp (h.weak w)
  obtain ⟨x,_,high⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  obtain ⟨y,_,low⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hv (i : R.X) : ‖R.character i b‖ = l + (R.character i w).re := by
    have hv' : R.character i b = ((l + (R.character i w).re : ℝ) : ℂ) := by
      change R.character i ((l : ℂ) • (1 : P.algebra) + (2 : ℂ)⁻¹ • (w + star w)) = _
      have hadd (a c : P.algebra) :
          R.character i (a+c) = R.character i a + R.character i c :=
        (R.character i).toAlgHom.map_add a c
      have hsmul (t : ℂ) (a : P.algebra) : R.character i (t • a) = t • R.character i a :=
        (R.character i).toAlgHom.toLinearMap.map_smul t a
      have hstar : R.character i (star w) = star (R.character i w) := map_star _ _
      have hone : R.character i 1 = 1 := (R.character i).toAlgHom.map_one
      rw [hadd, hsmul, hsmul, hadd, hstar, hone]
      simp only [smul_eq_mul,mul_one]
      apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      ring
    rw [hv', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (positive i)]
  have bottom i : l + (R.character y w).re ≤ ‖R.character i b‖ := by
    rw [hv]; exact add_le_add_right (low (Set.mem_univ i)) _
  have top i : ‖R.character i b‖ ≤ ‖R.character x b‖ := by
    rw [hv,hv]; exact add_le_add_right (high (Set.mem_univ i)) _
  have limit := (phase_moment_ratio P h b x (positive y) bottom top).sub_const l
  rw [hv x, add_sub_cancel_left] at limit
  exact ⟨x, fun i => high (Set.mem_univ i), limit⟩

end YM.OctoberReview
#print axioms YM.OctoberReview.directional_reading
