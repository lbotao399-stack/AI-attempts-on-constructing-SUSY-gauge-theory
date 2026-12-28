import XuGap.ActualFiniteBandUltralimitRiesz

/-! The actual Riesz measure is finite, with total mass at most the squared norm. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

open scoped ENNReal

def ballPlateau (r : ℝ) : C_c(FourMomentum, ℝ) where
  toContinuousMap := ⟨fun p => max 0 (min 1 (r+1-‖p‖)), by fun_prop⟩
  hasCompactSupport' := by
    apply (isCompact_closedBall (0:FourMomentum) (r+1)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    change max 0 (min 1 (r+1-‖p‖)) ≠ 0 at hp
    change dist p 0 ≤ r+1
    rw [dist_zero_right]
    by_contra! h
    apply hp
    have hh : r+1-‖p‖ ≤ 0 := by linarith
    exact max_eq_left (le_trans (min_le_right _ _) hh)

theorem ballPlateau_bounds (r : ℝ) (p : FourMomentum) :
    0 ≤ ballPlateau r p ∧ ballPlateau r p ≤ 1 := by
  change 0 ≤ max 0 (min 1 (r+1-‖p‖)) ∧ max 0 (min 1 (r+1-‖p‖)) ≤ 1
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem ballPlateau_one (r : ℝ) (p : FourMomentum) (hp : p ∈ closedBall 0 r) :
    ballPlateau r p = 1 := by
  change dist p 0 ≤ r at hp
  rw [dist_zero_right] at hp
  change max 0 (min 1 (r+1-‖p‖)) = 1
  rw [min_eq_left (by linarith),max_eq_right (by norm_num)]

theorem scalarFunctional_le_one (x : Hilbert U S e he) (f : C_c(FourMomentum, ℝ))
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) : scalarFunctional U S e he x f ≤ ‖x‖^2 := by
  have hk (p : FourMomentum) : ‖ccSymbol f p‖ ≤ 1 := by
    rw [ccSymbol,Complex.norm_real,Real.norm_of_nonneg (hf p).1]
    exact (hf p).2
  have hb : ‖ccRead U S e he f x‖ ≤ 1*‖x‖ := by
    unfold ccRead
    rw [readBounded_eq U S e he _ _ 1 hk]
    exact auxRead_bound U S e he _ _ 1 hk x
  change (⟪x,ccRead U S e he f x⟫_ℂ).re ≤ ‖x‖^2
  calc
    _ ≤ ‖⟪x,ccRead U S e he f x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖ccRead U S e he f x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (by simpa using hb) (norm_nonneg _)

theorem actualLimitMeasure_ball_le (x : Hilbert U S e he) (r : ℝ) :
    actualLimitMeasure U S e he x (closedBall 0 r) ≤ ENNReal.ofReal (‖x‖^2) := by
  unfold actualLimitMeasure
  exact (RealRMK.rieszMeasure_le_of_eq_one (scalarFunctional_nonneg U S e he x)
    (fun p => (ballPlateau_bounds r p).1) (isCompact_closedBall _ _) (ballPlateau_one r)).trans
    (ENNReal.ofReal_le_ofReal (scalarFunctional_le_one U S e he x _ (ballPlateau_bounds r)))

theorem actualLimitMeasure_mass_le (x : Hilbert U S e he) :
    actualLimitMeasure U S e he x univ ≤ ENNReal.ofReal (‖x‖^2) := by
  have hu : (⋃ n : ℕ, closedBall (0:FourMomentum) (n:ℝ)) = univ := by
    ext p
    simp only [mem_iUnion,mem_closedBall,dist_zero_right,mem_univ,iff_true]
    exact exists_nat_ge ‖p‖
  rw [← hu]
  have hm : Monotone (fun n : ℕ => closedBall (0:FourMomentum) (n:ℝ)) := by
    intro n m h
    exact closedBall_subset_closedBall (by exact_mod_cast h)
  rw [hm.measure_iUnion]
  exact iSup_le fun n => actualLimitMeasure_ball_le U S e he x n


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.ballPlateau_bounds
#print axioms XuGap.ActualUltraPreHilbert.ballPlateau_one
#print axioms XuGap.ActualUltraPreHilbert.scalarFunctional_le_one
#print axioms XuGap.ActualUltraPreHilbert.actualLimitMeasure_ball_le
#print axioms XuGap.ActualUltraPreHilbert.actualLimitMeasure_mass_le
end XuGap
