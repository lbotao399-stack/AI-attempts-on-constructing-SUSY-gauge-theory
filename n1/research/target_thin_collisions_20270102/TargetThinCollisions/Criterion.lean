import TargetThinCollisions.Reduction

/-! At each fixed order one prescribed pair suffices. The other occupied slots stay in the original joint intensity. -/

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

theorem reduce_at (hc : IsCutoff c) (hp : 0 < p m)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) (hj : 2 ≤ j)
    (hh : 0 < h) :
    scalar c K β' m j ↔
      upper (fun n => (K m n : ℝ)) (front c K β' hc m (p m) h hj) := by
  rw [← first_test hc hj hk]
  exact ⟨fun b => necessary hc hk b _ _,
    fun u => sufficient hc hp hh hb hk hz hr hv (upper_of u)⟩

theorem reduce_all {e : ℕ → ℝ} (A : OneArray c p K β' e) (hc : IsCutoff c)
    (hp : 0 < p m) (hb : A.Products)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hr : ∀ᶠ n in atTop, recovery (A.Z m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) :
    (∀ q, centerAt c K β' m q) ↔
      ∀ j, ∀ hj : 2 ≤ j, ∃ h : ℝ, 0 < h ∧
        upper (fun n => (K m n : ℝ)) (front c K β' hc m (p m) h hj) := by
  rw [on_array A hc hp hb hk hr hv]
  refine forall_congr' fun j => forall_congr' fun hj => exists_congr fun h => ?_
  exact and_congr_right fun _ => first_test hc hj hk _ _

end
end TargetThinCollisions

#print axioms TargetThinCollisions.reduce_at
#print axioms TargetThinCollisions.reduce_all
