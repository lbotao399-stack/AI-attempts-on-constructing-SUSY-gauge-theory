import ThermalWords.CountODE

/-! The full top coefficient is independent of the comparison mass after scaling. This argument also works if that coefficient vanishes. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {T : A}
variable {r : ℂ} {m : ℝ}

omit [NeZero n] in
theorem projected_derive (T : A) (m : ℝ) :
    HasDerivAt (fun x => projected F x T) (projected F m (insertion F * T)) m := by
  have d := (F.vacuum.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt m
    ((flow_derive (insertion F) m).mul_const T)
  simp only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',mul_assoc] at d
  exact d

theorem projected_exact (ht : ∀ i, col F true i * T = 0)
    (h : Filled F occupation) (hm : m < 1) :
    projected F m T = (1-(m:ℂ))^pairCount n * F.vacuum T := by
  have q := count_ode (projected_derive F T) (fun t => projected_trace F h t ht) hm
  have z : projected F 0 T = F.vacuum T := by
    change F.vacuum (flow _ 0 * _) = _
    rw [flow_zero,one_mul]
  rw [z] at q
  exact q

theorem top_mass (h : Filled F occupation) (hm : m < 1) (hr : r ≠ 0) (h2 : r^2 = 1 - (m:ℂ))
    (K : A) : F.vacuum (top (mixed F r) * (flow (insertion F) m * K)) =
      F.vacuum (top (col F true) * K) := by
  rw [← mul_assoc,move_top F h hr h2,smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc]
  have e (i : Slot n) : col F true i * (top (col F true) * K) = 0 := by
    rw [← mul_assoc,top_left F h,zero_mul]
  change _ * projected F m _ = _
  rw [projected_exact F e h hm,← h2,← pow_mul,double_count,← mul_assoc,
      inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr),one_mul]

#print axioms ThermalWords.projected_derive
#print axioms ThermalWords.projected_exact
#print axioms ThermalWords.top_mass

end ThermalWords
end
