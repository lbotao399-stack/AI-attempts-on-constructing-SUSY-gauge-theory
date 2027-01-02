import TargetThinSinglets.Marks

/-! Growth of finite polynomials with fixed coefficients. All bounds refer to one diverging sequence. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {z : ℕ → ℝ} {f g : ℕ → ℂ} {B : ℕ → ℝ}
theorem compare (h : slow z g)
    (b : ∀ᶠ n in atTop, ‖f n‖ ≤ ‖g n‖) : slow z f := by
  intro ε he
  filter_upwards [h ε he,b] with n hn hn'
  exact hn'.trans hn

theorem replace (h : slow z g) (b : ∀ᶠ n in atTop, f n = g n) : slow z f :=
  compare h (b.mono fun _ e => le_of_eq (congrArg norm e))

theorem power (hz : Tendsto z atTop atTop) (h : slow z f) (j : ℕ) :
    slow z (fun n => f n ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using slow.const hz (1 : ℂ)
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem complex_of_slow (h : slow z B) : slow z (fun n => (B n : ℂ)) := by
  intro ε he
  filter_upwards [h ε he] with n hn
  simpa using hn

theorem fixed_sum (hz : Tendsto z atTop atTop) (a : ℕ → ℕ → ℂ) (j : ℕ)
    (h : ∀ i ≤ j, slow z (a i)) : slow z (fun n => ∑ i ∈ range (j+1), a i n) := by
  induction j with
  | zero => simpa using h 0 le_rfl
  | succ j ih =>
    simp_rw [sum_range_succ _ (j+1)]
    exact (ih fun i hi => h i (by omega)).add (h _ le_rfl) hz

end
end TargetThinSinglets

#print axioms TargetThinSinglets.compare
#print axioms TargetThinSinglets.replace
#print axioms TargetThinSinglets.power
#print axioms TargetThinSinglets.complex_of_slow
#print axioms TargetThinSinglets.fixed_sum
