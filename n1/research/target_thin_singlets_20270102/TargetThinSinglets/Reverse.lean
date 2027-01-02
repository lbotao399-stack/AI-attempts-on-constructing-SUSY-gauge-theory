import TargetThinSinglets.Moments

/-! The last term in the actual mass triangle has coefficient one. Its norm is visible through a one-sided real upper estimate. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
theorem visible (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) (hj : j ≤ pfDegree N) :
    ‖(nativePoly N β c true).coeff j‖ ≤
      (TargetCenteredSusceptibility.read N β c hc (bareAddMark N ^ j)).re := by
  let a := (nativePoly N β c true).coeff
  have p := polynomial_nonneg N β hc
  have h : a j ≤ (nativePoly N β c false).coeff j := by
    rw [triangle _ _ hc _ hj,sum_range_succ]
    have e : 0 ≤ ∑ i ∈ range j, a i * (((pfDegree N-i).choose (j-i) : ℕ) : ℂ) := by
      exact sum_nonneg fun i _ => mul_nonneg (p i) (Nat.cast_nonneg _)
    simpa [a] using (le_add_of_nonneg_left (a := a j) e)
  have h' : ((nativePoly N β c true).coeff j).re ≤
      ((nativePoly N β c false).coeff j).re := (Complex.le_def.mp h).1
  rw [← coeval _ p j,additive_read _ _ hc _ hj,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  exact h'.trans (le_mul_of_one_le_left ((Complex.nonneg_iff.mp (p j)).1.trans h')
    (by exact_mod_cast Nat.factorial_pos j))

theorem scalar_of_moments (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (j : ℕ)
    (h : ∀ i ≤ j, upper (fun n => (K m n : ℝ)) (fun n => moments (K m n) (β' m n) c hc i)) :
    scalar c K β' m j := by
  obtain ⟨B,hB,hv⟩ := bare_upper hc hk j h
  intro ε he
  filter_upwards [fits hk j, hv, hB ε he] with n hn h' h''
  exact (visible _ _ hc _ hn).trans (h'.trans ((le_abs_self _).trans h''))

end
end TargetThinSinglets

#print axioms TargetThinSinglets.visible
#print axioms TargetThinSinglets.scalar_of_moments
