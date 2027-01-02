import TargetThinColours.Original

/-! A uniform lower fugacity gain from the actual per-root multiplicities. No claim of sharpness for a particular interacting law is needed. -/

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
def gain : ℝ := (6 : ℝ) ^ (1 / 3 : ℝ)

theorem gain_pos : 0 < gain := by
  unfold gain
  positivity

theorem gain_cube : gain ^ 3 = 6 := by
  rw [gain,← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem gain_bounds : 1 < gain ∧ gain < 2 := by
  constructor
  · by_contra! h
    have b := pow_le_pow_left₀ gain_pos.le h 3
    rw [gain_cube] at b
    norm_num at b
  · by_contra! h
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3
    rw [gain_cube] at b
    norm_num at b

theorem gain_local (k : ℕ) (h : k ≤ 3) : gain ^ k ≤ (Nat.descFactorial 3 k : ℝ) := by
  interval_cases k
  · norm_num
  · rw [pow_one]
    exact gain_bounds.2.le.trans (by norm_num [Nat.descFactorial])
  · exact (pow_le_pow_left₀ gain_pos.le gain_bounds.2.le 2).trans
      (by norm_num [Nat.descFactorial])
  · rw [gain_cube]
    norm_num [Nat.descFactorial]

theorem sum_sizes (r : Fin j → Root N) :
    ∑ x : Root N, Fintype.card (Row r x) = j := by
  rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv r),Fintype.card_fin]

theorem fibre_cap (r : Fin j → Root N) (h : (choices r).Nonempty) (x : Root N) :
    Fintype.card (Row r x) ≤ 3 := by
  obtain ⟨u,hu⟩ := h
  let a := colourFibres r ⟨u,hu⟩ x
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a a.injective

theorem gain_card (r : Fin j → Root N) (h : (choices r).Nonempty) :
    gain ^ j ≤ ((choices r).card : ℝ) := by
  rw [← multiplicity_eq,multiplicity,Nat.cast_prod]
  calc
    gain ^ j = ∏ x : Root N, gain ^ Fintype.card (Row r x) :=
      by rw [Finset.prod_pow_eq_pow_sum,sum_sizes]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => pow_nonneg gain_pos.le _)
      (fun x _ => gain_local _ (fibre_cap r h x))

end
end TargetThinColours

#print axioms TargetThinColours.gain
#print axioms TargetThinColours.gain_pos
#print axioms TargetThinColours.gain_cube
#print axioms TargetThinColours.gain_bounds
#print axioms TargetThinColours.gain_local
#print axioms TargetThinColours.sum_sizes
#print axioms TargetThinColours.fibre_cap
#print axioms TargetThinColours.gain_card
