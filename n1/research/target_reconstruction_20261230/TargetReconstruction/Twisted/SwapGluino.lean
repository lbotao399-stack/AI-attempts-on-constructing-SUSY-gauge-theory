import TargetReconstruction.Statements.AuxiliaryTwistSplit
import TargetReconstruction.Twisted.Hopping
import Step08ActualAxisSwapLatticeSource

/-! # Covariance of the signed gluino integrand under exchange of two axes -/

namespace TargetReconstruction.Step05
open Matrix Complex Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

private lemma pull_periodic (e : Equiv.Perm (Fin 4)) (U : GaugeField N) (k : Fin 4) :
    axisSitePull e (periodicHopping U (e k)) = periodicHopping (permuteGauge e U) k := by
  apply Matrix.ext
  intro p q
  have step : permuteSite e p.1 + unitStep (e k) = permuteSite e q.1 ↔ p.1 + unitStep k = q.1 := by
    rw [← permuteSite_step]
    change permuteSiteEquiv e (p.1 + unitStep k) = permuteSiteEquiv e q.1 ↔ _
    exact (permuteSiteEquiv e).injective.eq_iff
  rw [axisSitePull_apply]
  simp [periodicHopping, permuteGauge, permuteComponent, permuteSiteEquiv, Prod.map, step]

variable (i j : Fin 4) (h : i ≠ j) (s : Fin 4 → Bool)

private lemma swap_hopping (U : GaugeField N) (k : Fin 4) :
    actualLinearAxisSwap i j h (signedHopping (s ∘ Equiv.swap i j) U k) =
      signedHopping s (permuteGauge (Equiv.swap i j) U) (Equiv.swap i j k) := by
  simp only [signedHopping, Function.comp_apply]
  split
  · exact actualLinearAxisSwap_hop i j k h (seam N k) U
  · have hp := pull_periodic (Equiv.swap i j) U (Equiv.swap i j k)
    rw [Equiv.swap_apply_self] at hp
    rw [actualLinearAxisSwap_apply, hp, spin_periodicHopping, mul_assoc, spin_mul,
      (actual_axisSwapSpin_binding i j h).1, spin_one, mul_one]

private lemma swap_hermitian (U : GaugeField N) :
    actualLinearAxisSwap i j h (signedHermitian (s ∘ Equiv.swap i j) U) =
      -signedHermitian s (permuteGauge (Equiv.swap i j) U) := by
  unfold signedHermitian
  rw [map_mul, actualLinearAxisSwap_grading, neg_mul]
  simp only [map_add, map_neg, map_one, map_sum, map_sub, map_mul, map_smul, map_star,
    actualLinearAxisSwap_gamma, swap_hopping]
  congr 3
  exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun _ => rfl

/-- Reversing the grading replaces the scalar argument by its negative. -/
private lemma swap_cfc (F : FieldOp N ≃⋆ₐ[ℝ] FieldOp N) {A B : FieldOp N}
    (e : F A = -B) (f : ℝ → ℝ) : F (cfc f A) = cfc (fun x => f (-x)) B := by
  have iff : IsSelfAdjoint A ↔ IsSelfAdjoint B := by
    have inj : Function.Injective F := F.injective
    rw [isSelfAdjoint_iff, ← inj.eq_iff, map_star, e, star_neg, neg_inj, isSelfAdjoint_iff]
  by_cases ha : IsSelfAdjoint A
  · have hc : Continuous F := F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    rw [StarAlgHomClass.map_cfc F f A (A.finite_real_spectrum.continuousOn _) hc ha (ha.map F),
      e, cfc_comp_neg f B ((B.finite_real_spectrum.image _).continuousOn _) (iff.mp ha)]
  · rw [cfc_apply_of_not_predicate A ha, map_zero, cfc_apply_of_not_predicate B (mt iff.mpr ha)]

private lemma swap_operator (u m : ℝ) (U : GaugeField N) :
    actualLinearAxisSwap i j h (signedOperator u m (s ∘ Equiv.swap i j) U) =
      signedOperator u m s (permuteGauge (Equiv.swap i j) U) := by
  unfold signedOperator
  rw [Complex.coe_smul, map_add, map_smul, map_one, map_smul, map_add, map_one, map_mul,
    actualLinearAxisSwap_grading, swap_cfc _ (swap_hermitian i j h s U)]
  simp only [mul_neg, neg_div, Real.tanh_neg, cfc_neg, neg_mul, neg_neg]

private lemma swap_trace (A : FieldOp N) : trace (actualLinearAxisSwap i j h A) = trace A := by
  rw [actualLinearAxisSwap_apply, trace_mul_cycle, spin_mul, (actual_axisSwapSpin_binding i j h).1,
    spin_one, one_mul]
  exact Fintype.sum_equiv (permuteComponent (N:=N) (Equiv.swap i j)) _ _ fun _ => rfl

include h in
private lemma swap_weight (u : ℝ) (U : GaugeField N) :
    signedWeight u (s ∘ Equiv.swap i j) U =
      signedWeight u s (permuteGauge (Equiv.swap i j) U) := by
  unfold signedWeight
  rw [← swap_trace i j h, swap_cfc _ (swap_hermitian i j h s U)]
  simp only [mul_neg, neg_div, Real.cosh_neg]

include h in
lemma signedIntegrand_swap (u m : ℝ) (U : GaugeField (N*2)) :
    signedIntegrand u m (s ∘ Equiv.swap i j) U =
      signedIntegrand u m s (permuteGauge (Equiv.swap i j) U) := by
  unfold signedIntegrand
  rw [actual_fermionLinks_permutation, swap_weight i j h]
  have hc := axisSwap_charge_operator_congr i j h
    (signedOperator u m (s ∘ Equiv.swap i j) (fermionLinks U))
  rw [swap_operator] at hc
  have hb := berezin_change hc.symm (axisSwapSourceFrame_det i j h) 1
  rw [map_one, mul_one, mul_one] at hb
  exact congrArg (_ * ·) hb.symm

end
end TargetReconstruction.Step05
