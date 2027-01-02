import TargetThinColours.Gain

/-! Coefficientwise lower comparison at the cube-root fugacity, using all legal coincidences. A triple at one root is extremal for the coloring comparison. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
open Polynomial TargetThinPressure

theorem valid_gain (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    (gain:ℂ)^j * cost β hc r ≤ ((choices r).card : ℂ) * cost β hc r := by
  rcases (choices r).eq_empty_or_nonempty with he|he
  · simp [cost_sum,he]
  apply mul_le_mul_of_nonneg_right _ (cost_ge β hc r)
  exact_mod_cast gain_card r he

theorem gain_degree (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    (nativePoly N β c true).coeff j * (gain:ℂ)^j ≤ amplitude N β hc j := by
  have h : (0:ℂ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [amplitude,le_div_iff₀ h,show (nativePoly N β c true).coeff j * (gain:ℂ)^j *
      j.factorial = (gain:ℂ)^j * (j.factorial * (nativePoly N β c true).coeff j) by ring,
    ← sum_roots N β hc j,Finset.mul_sum,labelled_eq]
  exact sum_le_sum fun r _ => valid_gain β hc r

theorem larger (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    ratio N β hc (gain * t) ≤ (budget N β hc t).re := by
  have h : actualCenterPartition N β c ((gain*t : ℝ) : ℂ) ≤ budget N β hc t := by
    rw [← center_all N β hc,budget,Polynomial.eval_eq_sum_range,Complex.ofReal_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gain_degree N β hc j) (pow_nonneg (by exact_mod_cast ht) _)
  rw [opposite_ratio N β hc] at h
  exact (Complex.le_def.mp h).1

theorem sharp_local (r : Root N) {g : ℝ}
    (h : g^3 ≤ ((choices (fun _ : Fin 3 => r)).card : ℝ)) :
    g ≤ gain := by
  have c3 : (choices (fun _ : Fin 3 => r)).card = 6 := by
    rw [volume,Finset.prod_eq_single r]
    · simp [Nat.factorial]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [c3] at h
  by_contra! hh
  have hpow := pow_lt_pow_left₀ hh gain_pos.le (show 3 ≠ (0:ℕ) by decide)
  rw [gain_cube] at hpow
  norm_num at h
  exact (not_lt.mpr h) hpow

end
end TargetThinColours

#print axioms TargetThinColours.valid_gain
#print axioms TargetThinColours.gain_degree
#print axioms TargetThinColours.larger
#print axioms TargetThinColours.sharp_local
