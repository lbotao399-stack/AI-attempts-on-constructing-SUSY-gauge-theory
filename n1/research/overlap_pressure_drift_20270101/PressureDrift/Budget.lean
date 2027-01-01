import PressureDrift.Slope

/-! Use the same analytic majorant to bound the logarithms, pay the endpoints and control the derivative. Neither pressure is assumed larger. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {l' r h t V B M k : ℝ} {f g : ℂ → ℂ}

theorem cap_log (p : 0 ≤ M) {E : Envelope l' r h t V B (normalize M V f)}
    (u : Record E) {x : ℝ} (hx : x ∈ Icc l' r) {T : ℝ} (cheap : guard u x ≤ T) :
    Real.exp (-(V*T)) ≤ ‖f x‖ := by
  have a := (div_le_iff₀ E.hv).mp ((guard_log u hx).trans cheap)
  have c : -(V*T) ≤ Real.log ‖normalize M V f x‖ := by linarith
  have low := (Real.le_log_iff_exp_le (norm_pos_iff.mpr (E.nz _ hx))).mp c
  refine low.trans ?_
  rw [norm_normalize]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg p E.hv.le)))

theorem guard_pair (m : 0 ≤ M)
    (A : Envelope l' r h t V B (normalize M V f))
    (P : Envelope l' r h t V B (normalize M V g)) (hk : 0 < k) :
    ∃ G, Budget l' r k (2*allowance l' r t B k) G ∧
      Nonempty (Lifts l' r h (2*heightCap h t B) G (slope V f g)) ∧
      ∀ x ∈ Icc l' r, Real.exp (-(V*G x)) ≤ ‖f x‖ ∧ Real.exp (-(V*G x)) ≤ ‖g x‖ := by
  obtain ⟨a⟩ := produce A
  obtain ⟨p⟩ := produce P
  refine ⟨fun x => guard a x + guard p x,?_,?_,fun x hx => ?_⟩
  · rw [two_mul]
    exact budget_add (budget a hk) (budget p hk)
  · have eq : slope V (normalize M V f) (normalize M V g) = slope V f g := by
      funext x
      simp only [SlopeSelection.slope,derivative_normalize]
    rw [← eq]
    exact ⟨pair a p⟩
  · exact ⟨cap_log m a hx (le_add_of_nonneg_right (guard_nonneg p x)),
      cap_log m p hx (le_add_of_nonneg_left (guard_nonneg a x))⟩

end PressureDrift

#print axioms PressureDrift.cap_log
#print axioms PressureDrift.guard_pair
