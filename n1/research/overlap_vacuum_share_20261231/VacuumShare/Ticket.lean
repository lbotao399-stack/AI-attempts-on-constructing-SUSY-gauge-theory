import VacuumShare.Excess

/-! A quantitative common witness from one integral and an exponential cost. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]

theorem ticket {η M δ : ℝ} {f h : ℝ → ℝ} (mi : MeasurableSet I)
    (p : 0 < δ) (k : δ * (volume.real I + M) < η)
    (a : IntegrableOn f I) (b : IntegrableOn h I)
    (d : ∀ x ∈ I, f x ≤ 1 ∧ 0 ≤ h x)
    (v : η ≤ ∫ x in I, f x) (u : (∫ x in I, h x) ≤ M) :
    ∃ x ∈ I, δ < f x ∧ h x < 1/δ := by
  obtain ⟨_,pos⟩ := surplus p a b v u
  by_contra! bad
  have z : (∫ x in I, excess δ f h x) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem mi] with x hx
    exact le_of_not_gt fun y => (bad x hx (paid p (d x hx).1 (d x hx).2 y).1).not_lt
      (paid p (d x hx).1 (d x hx).2 y).2
  exact (sub_pos.mpr k).not_le (pos.trans z)

theorem log_ticket {θ δ V a : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hv : 0 < V) (ha : 0 < a)
    (t : Real.exp (θ * -(Real.log a / V)) < 1/δ) :
    Real.exp (-(Real.log (1/δ)/θ * V)) ≤ a := by
  have l := (Real.lt_log_iff_exp_lt (by positivity)).mpr t
  have b : -(Real.log a / V) < Real.log (1/δ) / θ :=
    (lt_div_iff₀ hθ).mpr (by linarith)
  rw [← neg_div, div_lt_iff₀ hv] at b
  exact (Real.le_log_iff_exp_le ha).mp (by linarith)

end VacuumShare

#print axioms VacuumShare.ticket
#print axioms VacuumShare.log_ticket
