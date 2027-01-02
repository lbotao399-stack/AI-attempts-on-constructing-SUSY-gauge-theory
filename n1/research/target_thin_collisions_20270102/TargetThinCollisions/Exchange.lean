import TargetThinCollisions.Shapes

/-! Exact exchangeability in the original vacuum, with the occupation confined to distinct slots. -/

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

theorem rearrange {v : Fin j → Slot N} (hv : Function.Injective v) (σ : Equiv.Perm (Fin j)) :
    (List.ofFn (v ∘ σ)).Perm (List.ofFn v) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (hv.comp σ.injective))
    (List.nodup_ofFn.mpr hv)).mpr ?_
  intro x
  simp only [List.mem_ofFn,Function.comp_apply]
  exact ⟨fun ⟨k,hk⟩ => ⟨σ k,hk⟩,fun ⟨k,hk⟩ => ⟨σ.symm k, by simpa using hk⟩⟩

theorem exchange (β : ℝ) (hc : IsCutoff c) {v : Fin j → Slot N}
    (hv : Function.Injective v) (σ : Equiv.Perm (Fin j)) :
    weight β hc (v ∘ σ) = weight β hc v := by
  rw [weight,weight,← atom_integral β hc,← atom_integral β hc]
  exact integral_congr_ae (Eventually.of_forall (atom_symmetry β hc
    (List.nodup_ofFn.mpr (hv.comp σ.injective)) (rearrange hv σ)))

theorem relocate {i k s t : Fin j} (a : i ≠ k) (b : s ≠ t) :
    ∃ σ : Equiv.Perm (Fin j), σ i = s ∧ σ k = t := by
  let e := Equiv.swap i s
  have u : e i = s := Equiv.swap_apply_left i s
  have v : s ≠ e k := u ▸ e.injective.ne a
  refine ⟨e.trans (Equiv.swap (e k) t),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,u,Equiv.swap_apply_of_ne_of_ne v b]

end
end TargetThinCollisions

#print axioms TargetThinCollisions.rearrange
#print axioms TargetThinCollisions.exchange
#print axioms TargetThinCollisions.relocate
