import SeedJets.Contraction

/-! The open unit ball in the original Lie algebra is preserved by the derivative. Its positive finite measure bounds the absolute determinant. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 HeldChart Matrix NormedSpace Filter Topology MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff ENNReal

def ball : Set (Fin 3 → ℝ) := {v | ‖generator v‖ < 1}

theorem ball_pos : 0 < volume ball := by
  have h : IsOpen ball := isOpen_lt generator.continuous.norm continuous_const
  exact h.measure_pos _ ⟨0,by simp [ball]⟩

theorem ball_fin : volume ball < ⊤ := by
  apply Bornology.IsBounded.measure_lt_top
  refine isBounded_iff_forall_norm_le.mpr ⟨‖decode‖,fun v hv => ?_⟩
  change ‖generator v‖ < 1 at hv
  have b := decode.le_opNorm (generator v)
  rw [read] at b
  exact b.trans (mul_le_of_le_one_right (norm_nonneg _) hv.le)

theorem volume_le (x : Fin 3 → ℝ) : |volumeFactor x| ≤ 1 := by
  let A := (fderiv ℝ (translation (link x)⁻¹) x).toLinearMap
  have le : A '' ball ⊆ ball := by
    rintro _ ⟨v,hv,rfl⟩
    exact (invariant x v).trans_lt hv
  have h := measure_mono (μ := volume) le
  rw [Measure.addHaar_image_linearMap] at h
  exact ENNReal.ofReal_le_one.mp ((ENNReal.mul_le_mul_iff_left ball_pos.ne' ball_fin.ne).mp
    (h.trans_eq (one_mul _).symm))

theorem ratio_eq (x : Fin 3 → ℝ) :
    HeldChart.density x / HeldChart.density 0 = jac x := by
  rw [at_zero,HeldChart.density,mul_div_cancel_left₀ _ coefficient.choose_spec.1.ne']

theorem ratio_unit (x : Fin 3 → ℝ) (h : jac x = volumeFactor x) :
    ‖((HeldChart.density x / HeldChart.density 0:ℝ):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,ratio_eq,h]
  exact volume_le x

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.ball
#print axioms XuGap.SeedJets.ball_pos
#print axioms XuGap.SeedJets.ball_fin
#print axioms XuGap.SeedJets.volume_le
#print axioms XuGap.SeedJets.ratio_eq
#print axioms XuGap.SeedJets.ratio_unit
