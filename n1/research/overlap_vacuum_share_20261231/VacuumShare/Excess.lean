import VacuumShare.Balance

/-! An overlap surplus pays for both a lower slope multiplier and an upper bound on the exponential cost. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

def excess (δ : ℝ) (f h : ℝ → ℝ) (x : ℝ) := max (f x - (δ + δ*h x)) 0

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
variable {M η δ : ℝ} {f h : ℝ → ℝ}

theorem cheap (I : Set ℝ) {M η : ℝ} (m : 0 ≤ M) (a : 0 < η) :
    ∃ δ > 0, δ * (volume.real I + M) < η := by
  have p : 0 < volume.real I + M + 1 := by positivity
  refine ⟨η / (volume.real I + M + 1), div_pos a p, ?_⟩
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos a p))
    (div_mul_cancel₀ _ p.ne')

theorem surplus (p : 0 < δ)
    (a : IntegrableOn f I) (b : IntegrableOn h I)
    (v : η ≤ ∫ x in I, f x) (u : (∫ x in I, h x) ≤ M) :
    IntegrableOn (excess δ f h) I ∧
      η - δ * (volume.real I + M) ≤ ∫ x in I, excess δ f h x := by
  have e : IntegrableOn (excess δ f h) I :=
    (a.sub ((integrable_const δ).add (b.const_mul δ))).pos_part
  have t : (∫ x in I, f x - excess δ f h x) ≤ δ * (volume.real I + M) := by
    refine SlopeSelection.priced p (a.sub e) b u (.of_forall fun x => ?_)
    have m := le_max_left (f x - (δ + δ*h x)) 0
    change f x - max (f x - (δ + δ*h x)) 0 ≤ _
    linarith
  rw [integral_sub a e] at t
  exact ⟨e, by linarith⟩

theorem paid {x : ℝ} (hd : 0 < δ) (f₁ : f x ≤ 1) (h₀ : 0 ≤ h x)
    (pos : 0 < excess δ f h x) : δ < f x ∧ h x < 1/δ := by
  have a : 0 < f x - (δ + δ*h x) := (lt_max_iff.mp pos).resolve_right (lt_irrefl _)
  constructor
  · linarith [mul_nonneg hd.le h₀]
  · rw [lt_div_iff₀ hd]
    linarith

end VacuumShare

#print axioms VacuumShare.cheap
#print axioms VacuumShare.surplus
#print axioms VacuumShare.paid
