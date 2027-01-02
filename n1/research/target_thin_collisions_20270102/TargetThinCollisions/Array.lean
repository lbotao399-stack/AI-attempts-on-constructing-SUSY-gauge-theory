import TargetThinCollisions.Segment

/-! Use the first part of the original product bound. No assertion is made about recovering it from the local test. -/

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

theorem cutoff (hc : IsCutoff c) (hp : 0 < p m)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) :
    (∀ q, centerAt c K β' m q) ↔
      ∀ j ≥ 2, ∃ h : ℝ, 0 < h ∧
        slow (fun n => (K m n : ℝ)) (closePrice c K β' hc m (p m) h j) := by
  rw [centered_iff hc hk]
  exact forall_congr' fun j => segment hc hp hb hk hz hr hv j

theorem on_array {e : ℕ → ℝ} (A : OneArray c p K β' e) (hc : IsCutoff c)
    (hp : 0 < p m) (hb : A.Products)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hr : ∀ᶠ n in atTop, recovery (A.Z m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) :
    (∀ q, centerAt c K β' m q) ↔
      ∀ j ≥ 2, ∃ h : ℝ, 0 < h ∧
        slow (fun n => (K m n : ℝ)) (closePrice c K β' hc m (p m) h j) := by
  obtain ⟨Y,ι,hY⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
  exact cutoff hc hp (hb.1 Y ι hY) hk (Eventually.of_forall (A.blocks m)) hr hv

end
end TargetThinCollisions

#print axioms TargetThinCollisions.cutoff
#print axioms TargetThinCollisions.on_array
