import PressureRatio.Fraction

/-! Choose the comparison rate before the cutoff. Only a tail of periods has to admit witnesses, with no uniformity in the cutoff threshold. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem slow (P : ℝ → ℕ → Prop) (h : ∀ ε > 0, ∀ᶠ i in atTop, P ε i) :
    ∃ a : ℕ → ℝ, (∀ i, 0 < a i) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ᶠ i in atTop, P (a i) i := by
  classical
  let b (n : ℕ) := 1/((n:ℝ)+1)
  have p (n : ℕ) : 0 < b n := by unfold b; positivity
  let f (i : ℕ) := Nat.findGreatest (fun n => P (b n) i) i
  have t : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n, h (b n) (p n)] with i e a
    exact Nat.le_findGreatest e a
  refine ⟨b ∘ f,fun i => p _,tendsto_one_div_add_atTop_nhds_zero_nat.comp t,?_⟩
  filter_upwards [h (b 0) (p 0)] with i a
  exact Nat.findGreatest_spec (P := fun n => P (b n) i) (Nat.zero_le i) a

theorem light_exp {V a : ℕ → ℝ} (v : ∀ i, 0 < V i) (p : ∀ i, 0 < a i)
    (t : Tendsto a atTop (𝓝 0)) :
    Light V (fun i => Real.exp (-(a i * V i))) := by
  refine ⟨fun _ => Real.exp_pos _,fun i => Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_pos (p i) (v i)).le),?_⟩
  refine t.congr fun i => ?_
  rw [Real.log_exp,neg_neg,mul_div_cancel_right₀ _ (v i).ne']

end PressureRatio

#print axioms PressureRatio.slow
#print axioms PressureRatio.light_exp
