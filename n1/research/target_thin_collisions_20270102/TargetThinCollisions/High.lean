import TargetThinCollisions.Prefix
import TargetThinCollisions.Criterion

/-! For crowded orders a single near pair controls the full coefficient, without a separated-word estimate or a matrix inverse. -/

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

theorem packing_pos (hd : 0 < d) (hh : 0 < h) : 0 < packing hd hh := by
  by_contra! e
  have b := packed hd (show 0 < h / 13 by positivity) (fun _ : Fin 1 => (0 : Space))
    (show packing hd hh < 1 by omega)
  obtain ⟨i,k,g,_⟩ := b
  omega

theorem crowded (hc : IsCutoff c) (hd : 0 < d) (hh : 0 < h)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (u : packing hd hh < j)
    (hj : 2 ≤ j) :
    scalar c K β' m j ↔ upper (fun n => (K m n : ℝ)) (front c K β' hc m d h hj) := by
  rw [← first_test hc hj hk]
  refine ⟨fun b => necessary hc hk b _ _,fun b => ?_⟩
  refine positive_bound (fun n => polynomial_nonneg (K m n) (β' m n) hc j)
    ((upper_of b).mono ?_)
  refine Eventually.of_forall fun n => ?_
  rw [closePrice,packed_eq _ _ _ _ hd hh u]
  have h1 : 1 ≤ (j.factorial:ℂ) := by exact_mod_cast Nat.factorial_pos j
  exact (Complex.le_def.mp (le_mul_of_one_le_left (polynomial_nonneg _ _ hc j) h1)).1

theorem crowded_total (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ) (hd : 0 < d)
    (hh : 0 < h) (u : packing hd hh < j) {i k : Fin j} (g : i ≠ k) :
    (j.factorial : ℂ) * (nativePoly N β c true).coeff j ≤
      ((packing hd hh + 1).choose 2 : ℂ) * pairCost N β hc a d h i k :=
  prefix_bound N β hc a hd hh (Nat.lt_succ_self _) (Fin.castLEEmb u) g

end
end TargetThinCollisions

#print axioms TargetThinCollisions.packing_pos
#print axioms TargetThinCollisions.crowded
#print axioms TargetThinCollisions.crowded_total
