import TargetThinCollisions.High

/-! For each fixed period one finite length plus near contributions of higher orders recovers every centered bound. No array data enter. -/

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

theorem prefix_test (hc : IsCutoff c) (hd : 0 < d) (hh : 0 < h)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) :
    (∀ q, centerAt c K β' m q) ↔
      centerAt c K β' m (2 * packing hd hh) ∧
      ∀ j, packing hd hh < j → ∀ hj : 2 ≤ j,
        upper (fun n => (K m n : ℝ)) (front c K β' hc m d h hj) := by
  constructor
  · intro H
    exact ⟨H _,fun j hj g => (crowded hc hd hh hk hj g).mp ((centered_iff hc hk).mp H j)⟩
  rintro ⟨⟨B,hB,hb⟩,v⟩
  refine (centered_iff hc hk).mpr fun j => ?_
  rcases le_or_gt j (packing hd hh) with u|u
  · apply from_centered hc hk
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with n hn
    exact ⟨hn.1,fun P hP => hn.2 P (hP.trans (Nat.mul_le_mul_left 2 u))⟩
  · have g : 2 ≤ j := by have := packing_pos hd hh; omega
    exact (crowded hc hd hh hk u g).mpr (v j u g)

theorem price_criterion (hc : IsCutoff c) (hd : 0 < d) (hh : 0 < h)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) :
    (∀ q, centerAt c K β' m q) ↔
      (∀ j ≤ packing hd hh, scalar c K β' m j) ∧
      ∀ j, packing hd hh < j → ∀ hj : 2 ≤ j,
        upper (fun n => (K m n : ℝ)) (front c K β' hc m d h hj) := by
  rw [centered_iff hc hk]
  refine ⟨fun b => ⟨fun j _ => b j,fun j u g => (crowded hc hd hh hk u g).mp (b j)⟩,?_⟩
  rintro ⟨b,v⟩ j
  rcases le_or_gt j (packing hd hh) with u|u
  · exact b j u
  have g : 2 ≤ j := by have := packing_pos hd hh; omega
  exact (crowded hc hd hh hk u g).mpr (v j u g)

end
end TargetThinCollisions

#print axioms TargetThinCollisions.prefix_test
#print axioms TargetThinCollisions.price_criterion
