import TargetThinCollisions.Criterion

/-! One fixed finite list of separated words controls the complement simultaneously for all recovering rows. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding factors word
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {d h a : ℝ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}

def rowNorm (u : Bool → ℂ) : ℝ := ∑ i, ‖u i / 2‖

theorem row_nonneg (u : Bool → ℂ) : 0 ≤ rowNorm u :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem term_le (X : RawArray p K F) (c : SU2 → ℝ) (β' : ℕ → ℕ → ℝ)
    {hp : 0 < p m} {hh : 0 < h} (r : ℕ → Bool → ℂ)
    (v : Fin j → Tag hp hh) (n : ℕ) :
    ‖term X c β' r v n‖ ≤ rowNorm (r n) ^ j * ‖X.value c β' m n (patched X v)‖ := by
  rw [term,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _i : Fin j, rowNorm (r n) := prod_le_prod
      (fun _ _ => norm_nonneg _) (fun i _ => single_le_sum
        (f := fun u => ‖r n u / 2‖) (fun _ _ => norm_nonneg _) (mem_univ (v i).1))
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem finite_norms {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℂ)
    (b : ∀ i ∈ s, ∃ t : ℝ, ∀ᶠ n in atTop, ‖f n i‖ ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∑ i ∈ s, ‖f n i‖ ≤ C := by
  obtain ⟨C,hC⟩ := finite_readings s (fun n i => (‖f n i‖ : ℂ)) (by simpa using b)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [hC] with n hn
  change ‖∑ i ∈ s, (‖f n i‖ : ℂ)‖ ≤ C at hn
  rw [← Complex.ofReal_sum,Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at hn
  exact hn.trans (le_max_left _ _)

end
end TargetThinCollisions

#print axioms TargetThinCollisions.rowNorm
#print axioms TargetThinCollisions.row_nonneg
#print axioms TargetThinCollisions.term_le
#print axioms TargetThinCollisions.finite_norms
