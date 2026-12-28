import XuGap.SpectralCells

/-!
# Operator-norm convergence of step waves

On a bounded band the lower spatial momentum has the same bound
as the energy. The pointwise limit in the translation parameter
therefore holds in operator norm, with no finite-rank assumption.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap

theorem offsetPhase_one (k x : Momentum) : ‖offsetPhase k x - 1‖ ≤ 2 * ‖x‖ * ‖k‖ := by
  have h := phaseSlope_mul one_ne_zero ⟪x,k⟫_ℝ
  rw [Complex.ofReal_one,inv_one,one_mul,timePhase,one_mul] at h
  unfold offsetPhase
  rw [← h,norm_mul,Complex.norm_real,mul_assoc]
  exact mul_le_mul (phaseSlope_le _ _) (norm_inner_le_norm (𝕜 := ℝ) x k)
    (norm_nonneg _) (by norm_num)

theorem offsetPhase_change (k l x : Momentum) :
    ‖offsetPhase k x - offsetPhase l x‖ ≤ 2 * ‖x‖ * ‖k-l‖ := by
  have h : offsetPhase k x = offsetPhase l x * offsetPhase (k-l) x := by
    rw [offsetPhase,offsetPhase,offsetPhase,← Complex.exp_add,← add_mul,
      ← Complex.ofReal_add,← inner_add_right,add_sub_cancel]
  rw [h,← mul_sub_one,norm_mul,show ‖offsetPhase l x‖ = 1 by simp [offsetPhase,
    Complex.norm_exp],one_mul]
  exact offsetPhase_one _ _

theorem wave_error (p q : FourMomentum) (x : Momentum) :
    ‖translationWave (splitPosition x) p - translationWave (splitPosition x) q‖ ≤
      4 * ‖x‖ * dist p q := by
  have h (p) := scaled_phase 1 p x
  simp only [one_smul] at h
  rw [← h,← h]
  refine (offsetPhase_change _ _ _).trans ?_
  rw [← map_sub,dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (jointVector_norm _) (by positivity)).trans_eq (by ring)

structure BandGrid (E : ℝ) where
  q : ℕ → SimpleFunc FourMomentum FourMomentum
  size : ∀ n p, ‖q n p‖ ≤ E
  dist_le : ∀ n p, p ∈ closedBall (0:FourMomentum) E → dist p (q n p) ≤ 1/((n:ℝ)+1)

variable {E : ℝ}

theorem band_grid (he : 0 ≤ E) : Nonempty (BandGrid E) := by
  choose q hq he' using fun n : ℕ => finite_mesh (isCompact_closedBall (0:FourMomentum) E)
    (mem_closedBall_self he) (by positivity : 0 < 1/((n:ℝ)+1))
  exact ⟨⟨q,fun n p => by simpa [mem_closedBall] using hq n p,
    fun n p hp => (he' n p hp).le⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (b : BandGrid E)

theorem BandGrid.tag (n : ℕ) (i : (b.q n).range) : ‖i.val‖ ≤ E := by
  obtain ⟨p,hp⟩ := SimpleFunc.mem_range.mp i.property
  rw [← hp]
  exact b.size _ _

theorem BandGrid.approx (x : Momentum) (n : ℕ) :
    ‖S.stepWave (b.q n) E x - S.U (splitPosition x) * S.cut E‖ ≤
      4 * ‖x‖ * (1/((n:ℝ)+1)) := by
  unfold JointSpectrum.stepWave JointSpectrum.U JointSpectrum.cut
  rw [← S.mul (translationWave_bounded _) (energySymbol_bounded _),
      ← S.sub (step_bounded _ _ _) ((translationWave_bounded _).product (energySymbol_bounded _))]
  apply S.future_cost ((step_bounded _ _ _).diff
    ((translationWave_bounded _).product (energySymbol_bounded _))) (by positivity)
  intro p hp
  by_cases h : p.1 ≤ E
  · rw [stepSymbol,energySymbol,if_pos h,mul_one,mul_one,norm_sub_rev]
    exact (wave_error _ _ _).trans
      (mul_le_mul_of_nonneg_left (b.dist_le n _ (mesh_ball hp h)) (by positivity))
  · simp only [stepSymbol,energySymbol,if_neg h,mul_zero,sub_self,norm_zero]
    positivity

theorem BandGrid.limit (x : Momentum) :
    Tendsto (fun n => S.stepWave (b.q n) E x) atTop (𝓝 (S.U (splitPosition x) * S.cut E)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (b.approx S x) (by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * ‖x‖))

#print axioms XuGap.offsetPhase_one
#print axioms XuGap.offsetPhase_change
#print axioms XuGap.wave_error
#print axioms XuGap.band_grid
#print axioms XuGap.BandGrid.tag
#print axioms XuGap.BandGrid.approx
#print axioms XuGap.BandGrid.limit

end XuGap
