import PressureRatio.Damped

/-! Strict improvement over unweighted visibility on analytic rows. Any fixed positive log price per unit volume can still give positive energy at every coupling. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

theorem larger_energy (i N : ℕ) (x : ℝ) :
    larger.en i N x = (3 / (4*Real.pi^2) * Real.exp (-x)) / Real.exp i := by
  have h := congrArg (fun a : ℝ => a / Real.exp i) (row_energy 1 i N x)
  simp only [div_div,one_mul,Model.en,exampleRow] at h
  simpa only [larger,Model.en,exampleRow,pow_two,one_mul] using h

theorem larger_sign : SignTest larger (exponential 1) := by
  intro B ε hε
  refine Eventually.of_forall fun i x _ c _ H r e a _ => ?_
  have le : 0 ≤ e := ge_of_tendsto' a.energy fun _ => by rw [larger_energy]; positivity
  have := a.pos
  exact (neg_nonpos.mpr le).trans (by unfold exponential; positivity)

theorem separation :
    Input larger (exponential 1) ∧ detected (panel larger (exponential 1)) ∧
      ¬ detected (sharePair larger) := by
  exact ⟨⟨larger_frame,larger_point,light_larger,larger_sign⟩,detection zero_le_one,
    (invisible zero_lt_one).2.2.2⟩

theorem extensive {t : ℝ} (p : 0 < t) :
    Frame (exampleRow t) ∧ JointPoint (exampleRow t) ∧
    (∀ i, 0 < exponential t i ∧ exponential t i ≤ 1 ∧
      -Real.log (exponential t i) / (exampleRow t).V i = t) ∧
    SignTest (exampleRow t) (exponential t) ∧ detected (panel (exampleRow t) (exponential t)) ∧
    ∀ x : ℝ, ∀ a c : ℕ → ℕ, ∀ H r e : ℕ → ℝ,
      (∀ n, (exampleRow t).At x (a n) c (H n) (r n) (e n)) → ¬ Tendsto e atTop (𝓝 0) := by
  refine ⟨example_frame p.le,example_point p.le,?_,?_,detection p.le,persists p⟩
  · intro i
    refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)),?_⟩
    simp only [exponential,exampleRow,Real.log_exp,neg_neg,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  · intro B ε hε
    refine Eventually.of_forall fun i x _ c _ H r e a _ => ?_
    rw [row_limit a]
    have := a.pos
    exact (neg_nonpos.mpr (by positivity)).trans (by unfold exponential; positivity)

end PressureRatio

#print axioms PressureRatio.larger_energy
#print axioms PressureRatio.larger_sign
#print axioms PressureRatio.separation
#print axioms PressureRatio.extensive
