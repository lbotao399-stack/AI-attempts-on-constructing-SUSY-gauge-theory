import RealSlopes.Choice

/-! Transfer a single analytic witness to any prescribed positive-length part of the physical window. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

namespace TrialShift

theorem move_point {θ V l h : ℝ} {B : ℝ≥0∞} {f : ℂ → ℂ}
    (u : 0 < θ) (v : 0 < V) (b : B ≠ ∞) (w : l < h)
    (pos : ∀ x ∈ Icc l h, 0 < ‖f (x : ℝ)‖)
    (t : (∫⁻ x in Icc l h, ENNReal.ofReal (Real.exp (θ * -(Real.log ‖f x‖ / V)))) ≤ B) :
    ∃ x ∈ Icc l h, Real.exp (-((B.toReal/(h-l)+1)/θ * V)) ≤ ‖f x‖ := by
  by_contra! bad
  let M := B.toReal/(h-l)+1
  have d := sub_pos.mpr w
  have high : ENNReal.ofReal M * volume (Icc l h) ≤ B := by
    rw [← setLIntegral_const]
    refine le_trans ?_ t
    refine setLIntegral_mono' measurableSet_Icc ?_
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have r : Real.log ‖f x‖ < -(M/θ * V) := (Real.log_lt_iff_lt_exp (pos x hx)).mpr (bad x hx)
    have e : M/θ < -(Real.log ‖f x‖ / V) := by
      rw [← neg_div, lt_div_iff₀ v]
      linarith
    have j := (div_lt_iff₀ u).mp e
    linarith [Real.add_one_le_exp (θ * -(Real.log ‖f x‖ / V))]
  have mp : 0 ≤ M := by unfold M; positivity
  have j := ENNReal.toReal_mono b high
  rw [Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal mp,
    ENNReal.toReal_ofReal d.le] at j
  unfold M at j
  rw [add_mul, div_mul_cancel₀ _ d.ne', one_mul] at j
  linarith

end TrialShift

#print axioms TrialShift.move_point
