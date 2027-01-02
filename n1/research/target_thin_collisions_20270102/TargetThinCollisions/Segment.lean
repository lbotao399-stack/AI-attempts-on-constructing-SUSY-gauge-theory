import TargetThinCollisions.SingleOrder

/-! Short orders have empty strict contact. Each higher order admits a separate, arbitrarily small fixed radius. -/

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

theorem short (hj : j < 2) (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ) :
    localWeight N β hc a d h j = 0 := by
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨i,k,u,_⟩ := (mem_filter.mp hv).2
  omega

theorem segment (hc : IsCutoff c) (hp : 0 < p m)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) (j : ℕ) :
    scalar c K β' m j ↔
      (2 ≤ j → ∃ h : ℝ, 0 < h ∧
        slow (fun n => (K m n : ℝ)) (closePrice c K β' hc m (p m) h j)) := by
  refine ⟨fun b _ => ⟨1,one_pos,necessary hc hk b _ _⟩,fun b => ?_⟩
  by_cases u : 2 ≤ j
  · obtain ⟨h,hh,v⟩ := b u
    exact sufficient hc hp hh hb hk hz hr hv (upper_of v)
  apply sufficient hc hp (show (0:ℝ) < 1 from one_pos) hb hk hz hr hv
  refine upper_of ?_
  have e : closePrice c K β' hc m (p m) 1 j = fun _ => 0 :=
    funext fun n => short (by omega) _ _ _ _ _ _
  rw [e]
  exact slow.const hk 0

end
end TargetThinCollisions

#print axioms TargetThinCollisions.short
#print axioms TargetThinCollisions.segment
