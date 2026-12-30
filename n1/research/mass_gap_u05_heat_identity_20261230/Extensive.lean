import ThermalWords.TraceFree

/-! A volume-independent error after division by the number of pairs. The leading trace uses exactly the admitted overlap polarity. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU1SignScalarU01

theorem slots (n : ℕ) : Fintype.card (Slot n) = pairCount n * 2 := by
  rw [Fintype.card_congr (slotOrder n),Fintype.card_fin,mul_comm,double_count]

theorem rem_le (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u) :
    0 ≤ remainder U u ∧ remainder U u ≤ (pairCount n:ℝ) * Real.exp (-u) := by
  refine ⟨Finset.sum_nonneg fun _ _ => rem_nonneg _ _,?_⟩
  calc
    _ ≤ ∑ _i : Slot n, Real.exp (-u) / 2 := Finset.sum_le_sum fun i _ =>
      rem_bound (admitted_gap s i) hu
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,slots,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem trace_polarity (s : gaugeDensity β U ≠ 0) :
    (wilsonH U * polarity (wilsonH U)).trace = (traceAbs U : ℂ) := by
  let h := actual_wilson_hermitian U
  have hs : wilsonH U = spec h.eigenvectorUnitary.val h.eigenvalues := h.spectral_theorem
  rw [actual_polarity_is_spectral_sign β U s]
  conv_lhs => arg 1; lhs; rw [hs]
  rw [spec_mul _ h.eigenvectorUnitary.property.1,trace_spec h]
  apply congrArg Complex.ofReal
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply,h]
  split
  · rename_i he; rw [mul_one,abs_of_pos he]
  · rename_i he; rw [mul_neg_one,abs_of_nonpos (le_of_not_gt he)]

theorem log_bound (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u) :
    |Real.log (scalar U u) - u/2 * (wilsonH U * polarity (wilsonH U)).trace.re| ≤
      (pairCount n:ℝ) * Real.exp (-u) := by
  rw [log_scalar hn,trace_polarity s,Complex.ofReal_re,add_sub_cancel_left,
    abs_of_nonneg (rem_le s hu).1]
  exact (rem_le s hu).2

#print axioms ThermalWords.slots
#print axioms ThermalWords.rem_le
#print axioms ThermalWords.trace_polarity
#print axioms ThermalWords.log_bound

end ThermalWords
end
