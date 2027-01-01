import SignedPressure.Test

/-! It suffices to control each bounded-deficit row with some positive exponential discount, which may depend on the deficit cap and tolerance. The discount used for area need never be smaller than the one supplied by the sign. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def Sign (S : Disk F) (d : ℕ) (C : ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > 0, ∃ σ > 0, ∀ᶠ i in atTop,
    SignRow S d C B ε (Real.exp (-(σ*vol S d i))) i

theorem sign_of_energy (hd : 0 < d) (width : F.lo+4*C ≤ F.hi)
    (g : EnergyNonneg S) : Sign S d C := by
  intro B ε h
  refine ⟨1,one_pos,?_⟩
  exact sign_of_original hd width g (u := fun i => Real.exp (-(1*vol S d i)))
    (fun _ => Real.exp_pos _) B ε h

theorem raise_weight {B ε t y : ℝ} {i : ℕ} (e : 0 < ε) (z : t ≤ y)
    (s : SignRow S d C B ε t i) : SignRow S d C B ε y i := by
  intro x hx c h H r v k b
  exact (s x hx c h H r v k b).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right z k.pos.le) _) e.le)

theorem unit_row (h : Sign S d C) : AtScaleSign S d C (fun _ => 1) := by
  intro B ε p
  obtain ⟨σ,t,u⟩ := h B ε p
  filter_upwards [u] with i w
  have v : 0 < vol S d i := pow_pos (Energy.side_pos F.lo _) _
  exact raise_weight p (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos t v).le)) w

theorem test_with_sign (h : Sign S d C) (a : AreaTest S d C η) : Test S d C η := by
  intro B ε p
  obtain ⟨σ,t,u⟩ := h B ε p
  let v := min σ ε
  have z : 0 < v := lt_min t p
  filter_upwards [u,a _ (sub_lt_self _ p) _ z] with i w f
  have r : 0 < vol S d i := pow_pos (Energy.side_pos F.lo _) _
  refine ⟨Real.exp (-(v*vol S d i)),Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos z r).le),?_,?_,
    f.mono fun _ => from_region⟩
  · rw [Real.log_exp,neg_neg,mul_div_cancel_right₀ _ r.ne']
    exact min_le_right _ _
  · exact raise_weight p (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (min_le_left _ _) r.le))) w

end SignedPressure

#print axioms SignedPressure.sign_of_energy
#print axioms SignedPressure.raise_weight
#print axioms SignedPressure.unit_row
#print axioms SignedPressure.test_with_sign
