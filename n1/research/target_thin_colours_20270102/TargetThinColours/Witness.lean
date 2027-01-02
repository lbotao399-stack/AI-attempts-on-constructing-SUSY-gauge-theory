import TargetThinColours.Optimal

/-! The integrated physical budget and the unmarked massive-ratio input are equivalent after an allowed constant rescaling of radius. -/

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
open TargetThinPressure
variable {K : ℕ → ℕ → ℕ+} {m : ℕ} {β' : ℕ → ℕ → ℝ}

theorem measured_pos (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ measured N β c t := by
  unfold measured amount
  exact sum_nonneg fun j _ => mul_nonneg
    (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      (Nat.cast_nonneg _)) (pow_nonneg ht j)

theorem same_radius (hc : IsCutoff c) {t : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, 0 < t n ∧ t n ≤ 1)
    (hi : slow (fun n => (K m n : ℝ)) (fun n => (t n)⁻¹))
    (hv : slow (fun n => (K m n : ℝ))
      (fun n => measured (K m n) (β' m n) c (t n))) :
    witness hc K β' m := by
  refine ⟨t,ht,hi,hv.bound ?_⟩
  filter_upwards [ht] with n hn
  refine ⟨ratio_nonneg _ _ hc hn.1.le hn.2,?_⟩
  simpa only [← measured_eq _ _ hc,Complex.ofReal_re] using
    lower (K m n) (β' m n) hc hn.1.le

theorem measured_iff (hc : IsCutoff c) (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) :
    witness hc K β' m ↔
      ∃ t : ℕ → ℝ, (∀ᶠ n in atTop, 0 < t n ∧ t n ≤ 1) ∧
        slow (fun n => (K m n : ℝ)) (fun n => (t n)⁻¹) ∧
        slow (fun n => (K m n : ℝ))
          (fun n => measured (K m n) (β' m n) c (t n)) := by
  constructor
  · rintro ⟨t,ht,hi,hp⟩
    refine ⟨fun n => t n / 3,?_,?_,hp.bound ?_⟩
    · filter_upwards [ht] with n hn
      exact ⟨div_pos hn.1 (by norm_num),by linarith [hn.2]⟩
    · simpa only [div_eq_mul_inv,mul_inv_rev,inv_inv] using (slow.const hk (3:ℝ)).mul hi
    · filter_upwards [ht] with n hn
      have h : 0 ≤ t n / 3 := div_nonneg hn.1.le (by norm_num)
      exact ⟨measured_pos _ _ _ h,(mass_bounds _ _ hc h).2.trans_eq (by congr 1;ring)⟩
  · rintro ⟨t,ht,hi,hv⟩
    exact same_radius hc ht hi hv

end
end TargetThinColours

#print axioms TargetThinColours.measured_pos
#print axioms TargetThinColours.same_radius
#print axioms TargetThinColours.measured_iff
