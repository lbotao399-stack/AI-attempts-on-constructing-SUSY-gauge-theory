import VacuumShare.Ticket

/-! A one-sided constant close to one half from the additive comparison and a finite exponential moment. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

theorem close_share {α θ δ V a p : ℝ}
    (a0 : 0 < a) (p0 : 0 < p) (v : 0 < V)
    (l : α < 1/2) (hθ : 0 < θ) (t : 0 < δ)
    (b : p ≤ a + (1-2*α)*Real.exp (-(Real.log (1/δ)/θ*V))) :
    α - a/(a+p) ≤ δ + δ*Real.exp (θ * -(Real.log p/V)) := by
  by_cases u : Real.exp (θ * -(Real.log p/V)) < 1/δ
  · have y := log_ticket hθ t v p0 u
    have h : 2*α*p ≤ a := by nlinarith [mul_le_mul_of_nonneg_left y (show 0 ≤ 1-2*α by linarith)]
    have f : α ≤ a/(a+p) := (le_div_iff₀ (add_pos a0 p0)).mpr (by nlinarith)
    exact (sub_nonpos.mpr f).trans (by positivity)
  · have d := (div_le_iff₀ t).mp (le_of_not_gt u)
    linarith [div_pos a0 (add_pos a0 p0)]

theorem integral_lower {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    {M α γ δ : ℝ} {f h : ℝ → ℝ}
    (p : 0 < δ) (k : δ * (volume.real I + M) < (α-γ)*volume.real I)
    (a : IntegrableOn f I) (b : IntegrableOn h I)
    (u : (∫ x in I, h x) ≤ M)
    (s : ∀ᵐ x ∂volume.restrict I, α - f x ≤ δ+δ*h x) :
    γ * volume.real I ≤ ∫ x in I, f x := by
  have t : (∫ x in I, α - f x) ≤ δ * (volume.real I + M) :=
    SlopeSelection.priced p ((integrable_const α).sub a) b u s
  rw [integral_sub (integrable_const _) a,setIntegral_const,smul_eq_mul] at t
  linarith

end VacuumShare

#print axioms VacuumShare.close_share
#print axioms VacuumShare.integral_lower
