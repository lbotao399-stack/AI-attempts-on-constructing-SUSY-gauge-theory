import TargetThinSinglets.Physical

/-! For each order one fixed positive patch width suffices. Its value can depend on the order. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
open Classical
theorem contact_segment (hc : IsCutoff c) (hp : 0 < p m)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) (j : ℕ) :
    (∀ i ≤ j, scalar c K β' m i) ↔
      ∀ i ≤ j, 2 ≤ i → ∃ h : ℝ, ∃ hh : 0 < h,
        upper (fun n => (K m n : ℝ)) (price c K β' hc m hp hh i) := by
  constructor
  · intro a i hi hi'
    exact ⟨1,one_pos,(patch_iff hc hp one_pos hz hr i X).mp
      ((rem_test hc hp one_pos hb hk hz hr hv j).mp a i hi hi')⟩
  intro a
  apply (rem_test hc hp (show (0:ℝ) < 1 from one_pos) hb hk hz hr hv j).mpr
  intro i hi hi'
  obtain ⟨h,hh,b⟩ := a i hi hi'
  exact (rem_iff hc hp one_pos hb hk hz hr hv i).mp
    ((rem_iff hc hp hh hb hk hz hr hv i).mpr ((patch_iff hc hp hh hz hr i X).mpr b))

theorem one_array {e : ℕ → ℝ} (A : OneArray c p K β' e) (hc : IsCutoff c)
    (hp : 0 < p m) (hb : ∀ (Y : RawArray p K A.Z) ι, IsBare Y A.mix ι → Y.Bounded c β')
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hr : ∀ᶠ n in atTop, recovery (A.Z m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) :
    (∀ q, centerAt c K β' m q) ↔
      ∀ i ≥ 2, ∃ h : ℝ, ∃ hh : 0 < h,
        upper (fun n => (K m n : ℝ)) (price c K β' hc m hp hh i) := by
  obtain ⟨Y,ι,aY⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
  have f := contact_segment hc hp (hb Y ι aY) hk (Eventually.of_forall (A.blocks m)) hr hv
  rw [centered_iff hc hk]
  exact ⟨fun a i => (f i).mp (fun k _ => a k) i le_rfl,
    fun a i => (f i).mpr (fun k _ => a k) i le_rfl⟩

end
end TargetThinSinglets

#print axioms TargetThinSinglets.contact_segment
#print axioms TargetThinSinglets.one_array
