import XuGap.PhysicalBand

/-!
# Differentiation on a bounded band in operator norm

The Taylor remainder is uniform over the entire band, including
the vacuum and atoms on the boundary.
-/
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap

theorem derivative_quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a : V} {M : ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ‖f t - f 0 - t • a‖ ≤ ‖t‖^2 * M) :
    HasDerivAt f a 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => ‖t‖ * M) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_id.norm.tendsto (0:ℝ)).mul_const M).mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht' ht0
  have he : t ≠ 0 := ht0
  rw [zero_add,← inv_smul_smul₀ he a,← smul_sub,norm_smul,norm_inv,inv_mul_le_iff₀
    (norm_pos_iff.mpr he)]
  exact ht'.trans_eq (by ring)

theorem phase_remainder {z t B : ℝ} (hz : ‖z‖ ≤ B) (ht : ‖t‖*B ≤ 1) :
    ‖timePhase z t - 1 - (t:ℂ) * (Complex.I * z)‖ ≤ ‖t‖^2 * B^2 := by
  have hu : ‖(↑(t*z) : ℂ) * Complex.I‖ ≤ ‖t‖ * B := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  rw [show (t:ℂ) * (Complex.I * z) = (↑(t*z) : ℂ) * Complex.I by push_cast; ring,
    ← mul_pow]
  exact (Complex.norm_exp_sub_one_sub_id_le (hu.trans ht)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hu 2)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : ℝ} (S : JointSpectrum H) {f : FourMomentum → ℂ} {v : Momentum}

theorem BoundedSymbol.scale (z : ℂ) (hf : BoundedSymbol f) :
    BoundedSymbol (fun p => z * f p) :=
  BoundedSymbol.product (f := fun _ => z) ⟨measurable_const,‖z‖,fun _ => le_rfl⟩ hf

def DirectionSymbol (E : ℝ) (v : Momentum) (f : FourMomentum → ℂ) : Prop :=
  BoundedSymbol f ∧ ∀ p, ‖p.2‖ ≤ p.1 →
    f p = (↑⟪jointVector p,v⟫_ℝ : ℂ) * energySymbol E p

theorem JointSpectrum.bandWave_zero (E : ℝ) : S.bandWave E 0 = S.cut E := by
  rw [JointSpectrum.bandWave,S.move_zero,one_mul]

theorem JointSpectrum.bandWave_slope (h : DirectionSymbol E v f) :
    HasDerivAt (fun t : ℝ => S.bandWave E (t • v)) (Complex.I • S.read f) 0 := by
  let M := 2 * E * ‖v‖
  apply derivative_quadratic (M := M^2)
  have hc : Continuous (fun t : ℝ => ‖t‖ * M) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (by simp : ‖(0:ℝ)‖ * M < 1))] with t ht
  let x := splitPosition (t • v)
  have hb := (translationWave_bounded x).product (energySymbol_bounded E)
  have he : S.bandWave E (t • v) = S.read (fun p => translationWave x p * energySymbol E p) :=
    (S.mul (translationWave_bounded _) (energySymbol_bounded _)).symm
  rw [he,zero_smul,S.bandWave_zero,JointSpectrum.cut,← S.sub hb (energySymbol_bounded E),
    ← Complex.coe_smul,← S.scale Complex.I h.1,← S.scale _ (h.1.scale _),
    ← S.sub (hb.diff (energySymbol_bounded E)) ((h.1.scale _).scale _)]
  apply S.future_cost ((hb.diff (energySymbol_bounded E)).diff ((h.1.scale _).scale _))
    (by positivity)
  intro p hp
  rw [h.2 p hp]
  by_cases hu : p.1 ≤ E
  · have ha := mesh_ball hp hu
    rw [Metric.mem_closedBall,dist_zero_right] at ha
    have hz : ‖⟪jointVector p,v⟫_ℝ‖ ≤ M :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((jointVector_norm p).trans (by linarith)) (norm_nonneg _))
    have hi : translationWave x p = timePhase ⟪jointVector p,v⟫_ℝ t := by
      unfold x
      rw [← scaled_phase,offsetPhase,real_inner_smul_right,real_inner_comm v]
      rfl
    rw [energySymbol,if_pos hu,mul_one,mul_one,hi]
    exact phase_remainder hz (le_of_lt ht)
  · simp only [energySymbol,if_neg hu,mul_zero,sub_self,norm_zero]
    positivity

#print axioms XuGap.derivative_quadratic
#print axioms XuGap.phase_remainder
#print axioms XuGap.BoundedSymbol.scale
#print axioms XuGap.JointSpectrum.bandWave_zero
#print axioms XuGap.JointSpectrum.bandWave_slope

end XuGap
