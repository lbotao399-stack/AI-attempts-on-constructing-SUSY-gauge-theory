import XuGap.MeshLimit
import XuGap.AxisMotion

/-!
# Approximating the actual cut translations with future-cone frequencies

A grid of the full closed ball need not have future-pointing tags.
Choose all tags in the compact intersection with the forward cone.
The resulting cutoff waves converge in operator norm on each finite
band. No assumption on spectral multiplicity is used.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

private def segment (E : ℝ) := {p : FourMomentum | ‖p.2‖ ≤ p.1 ∧ p.1 ≤ E}

private theorem compact_segment (E : ℝ) : IsCompact (segment E) := by
  have hc : IsClosed (segment E) :=
    (isClosed_le continuous_snd.norm continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)
  exact (isCompact_closedBall (0:FourMomentum) E).of_isClosed_subset hc
    fun _ h => mesh_ball h.1 h.2

theorem future_position (p : FourMomentum) :
    ⟪axis 0,jointVector p⟫_ℝ = p.1 ∧
    ‖jointVector p - ⟪axis 0,jointVector p⟫_ℝ • axis 0‖ = ‖p.2‖ := by
  have h : ⟪axis 0,jointVector p⟫_ℝ = p.1 := by
    rw [jointVector_pair]
    change (1:ℝ)*p.1 + ⟪(0:Spatial),p.2⟫_ℝ = _
    rw [one_mul,inner_zero_left,add_zero]
  refine ⟨h,?_⟩
  rw [h,axis,← map_smul,← map_sub]
  have hes : p - p.1 • coordinateAxis 0 = ((0:ℝ),p.2) := by
    change (p.1 - p.1*(1:ℝ),p.2-p.1 • (0:Spatial)) = _
    simp
  rw [hes]
  have hs : ‖jointVector (0,p.2)‖^2 = ‖p.2‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    change ‖(0:ℝ)‖ ^ 2 + _ = _
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    rfl
  nlinarith [norm_nonneg (jointVector (0,p.2)),norm_nonneg p.2]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

private theorem cut_cost (E : ℝ) (q : SimpleFunc FourMomentum FourMomentum)
    (δ : ℝ) (hδ : 0 ≤ δ) (hq : ∀ p ∈ segment E, dist p (q p) ≤ δ)
    (x : Momentum) :
    ‖S.stepWave q E x - S.U (splitPosition x) * S.cut E‖ ≤ 4*‖x‖*δ := by
  unfold JointSpectrum.stepWave JointSpectrum.U JointSpectrum.cut
  rw [← S.mul (translationWave_bounded _) (energySymbol_bounded _),
    ← S.sub (step_bounded _ _ _) ((translationWave_bounded _).product (energySymbol_bounded _))]
  apply S.future_cost ((step_bounded _ _ _).diff
    ((translationWave_bounded _).product (energySymbol_bounded _))) (by positivity)
  intro p hp
  by_cases h : p.1 ≤ E
  · rw [stepSymbol,energySymbol,if_pos h,mul_one,mul_one,norm_sub_rev]
    exact (wave_error _ _ _).trans
      (mul_le_mul_of_nonneg_left (hq p ⟨hp,h⟩) (by positivity))
  · simp only [stepSymbol,energySymbol,if_neg h,mul_zero,sub_self,norm_zero]
    positivity

/-- A common sequence of tags works for every translation parameter. -/
theorem future_mesh {E : ℝ} (hE : 0 ≤ E) :
    ∃ q : ℕ → SimpleFunc FourMomentum FourMomentum,
      (∀ n p, ‖(q n p).2‖ ≤ (q n p).1 ∧ (q n p).1 ≤ E) ∧
      ∀ x, Tendsto (fun n => S.stepWave (q n) E x) atTop (𝓝 (S.U (splitPosition x) * S.cut E)) := by
  have h0 : (0:FourMomentum) ∈ segment E := ⟨(norm_zero : ‖(0:Spatial)‖ = 0).le,hE⟩
  choose q hq ha using fun n : ℕ => finite_mesh (compact_segment E) h0
    (by positivity : 0 < 1/((n:ℝ)+1))
  refine ⟨q,hq,fun x => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    cut_cost S E (q n) _ (by positivity : 0 ≤ 1/((n:ℝ)+1)) (fun p h => (ha n p h).le) x)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4*‖x‖))

#print axioms XuGap.NativeSchwartz.future_position
#print axioms XuGap.NativeSchwartz.future_mesh

end XuGap.NativeSchwartz
