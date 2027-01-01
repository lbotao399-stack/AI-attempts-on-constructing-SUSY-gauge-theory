import TargetCenteredSusceptibility.Tame

/-! Invariance of the integrated centered partition under reflection of the entire complex mass variable. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

theorem weighted_even (s : OnSupport N c) (β : ℝ) (U : GaugeField (N*2)) (z : ℂ) :
    (wilsonWeight β c U : ℂ) * berezin (gaussian (nativeA U + (-z) • nativeB U true)) =
    (wilsonWeight β c U : ℂ) * berezin (gaussian (nativeA U + z • nativeB U true)) := by
  by_cases w : wilsonWeight β c U = 0
  · simp [w]
  obtain ⟨r,k,j⟩ := s β U w
  have t := congrArg (Polynomial.eval z) (centeredPoint_even (opposite N) (fermionLinks U) r k j)
  rw [eval_comp,eval_neg,eval_X,centeredPoint,point_eval,point_eval] at t
  exact congrArg ((wilsonWeight β c U : ℂ) * ·) t

theorem partition_even (s : OnSupport N c) (β : ℝ) (z : ℂ) :
    actualCenterPartition N β c (-z) = actualCenterPartition N β c z := by
  unfold actualCenterPartition
  refine congrArg (fun a : ℂ => a / vacuumZ N β c) ?_
  apply integral_congr_ae
  filter_upwards [] with U
  have w := weighted_even s β U z
  rw [centered_affine,centered_affine] at w
  exact w

theorem native_even (hc : IsCutoff c) (s : OnSupport N c) (β : ℝ) :
    (nativePoly N β c true).comp (-X) = nativePoly N β c true := by
  apply Polynomial.funext
  intro z
  rw [eval_comp,eval_neg,eval_X,center_all _ _ hc,center_all _ _ hc]
  exact partition_even s β z

theorem odd_zero (hc : IsCutoff c) (s : OnSupport N c) (β : ℝ) {j : ℕ} (h : Odd j) :
    (nativePoly N β c true).coeff j = 0 := by
  have t := flip_coeff (nativePoly N β c true) j
  rw [native_even hc s β,h.neg_one_pow] at t
  linear_combination t / 2

theorem contact (hc : IsCutoff c) (s : OnSupport N c) (β : ℝ) :
    (nativePoly N β c true).coeff 2 =
      actualShiftSecond N β c + 3 * (Fintype.card (Lattice N) : ℂ) := by
  rw [center_second_coeff]
  exact targetCenterSecond_eq N β c (nativeSecondJet_of_cutoff_guard N β c hc (s β))

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.weighted_even
#print axioms TargetCenteredSusceptibility.partition_even
#print axioms TargetCenteredSusceptibility.native_even
#print axioms TargetCenteredSusceptibility.odd_zero
#print axioms TargetCenteredSusceptibility.contact
