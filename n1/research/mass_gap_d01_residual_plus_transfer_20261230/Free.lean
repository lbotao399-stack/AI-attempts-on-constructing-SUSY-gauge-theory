import MassLift.Replacement

/-! The constant test is faithful on the whole dimension-three space. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped ContDiff
open LatticeGap LatticeDag
open XuGap.ActualFiniteSU2OverlapU01
open Module
/-- The coefficient of a general smooth gluino at the origin. -/
def jet0 (Φ : Smooth) : (Fin 12 → ℂ) →ₗ[ℂ] (Fin Φ.size → ℂ) :=
  Fintype.linearCombination ℂ fun j k => Φ.ψ k (slotCode.symm j).1 0 (slotCode.symm j).2

theorem value_spin (Φ : Smooth) (α : Fin 4) (a : Fin 3) :
    ExteriorAlgebra.map (jet0 Φ) (frozen.value (FreeAlgebra.ι ℂ (Letter.gluino [] α, a))) =
      Φ.value (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) := by
  rw [frozen_spin, ExteriorAlgebra.map_apply_ι, jet0,
    Fintype.linearCombination_apply_single, one_smul, Equiv.symm_apply_apply]
  simp only [Smooth.value, FreeAlgebra.lift_ι_apply]
  rfl

theorem value_from_constant (Φ : Smooth) {P : Raw} (hp : P ∈ polyDim 6) :
    ExteriorAlgebra.map (jet0 Φ) (frozen.value P) = Φ.value P :=
  agree ((ExteriorAlgebra.map (jet0 Φ)).comp frozen.value) Φ.value (value_spin Φ) hp

theorem class_iff {P Q : Raw} (hp : P ∈ polyDim 6) (hq : Q ∈ polyDim 6) :
    classicalZero.mkQ P = classicalZero.mkQ Q ↔ frozen.value P = frozen.value Q := by
  refine ⟨class_test, fun e => ?_⟩
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine (Submodule.mem_iInf _).2 fun Φ => ?_
  change Φ.value (P - Q) = 0
  rw [map_sub, ← value_from_constant Φ hp, ← value_from_constant Φ hq, e, sub_self]

theorem no_free_kernel : freeNull ⊓ Label.dim 6 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  intro V h
  obtain ⟨P, hp, he⟩ := (show V.1 ∈ labelsUpTo 6 from h.2)
  have h0 : frozen.eval V.1 = 0 :=
    (Submodule.mem_iInf _).1 h.1 ⟨frozen, frozen_free⟩
  rw [← he, Smooth.eval, Submodule.mkQ_apply, Submodule.liftQ_apply] at h0
  have e := (class_iff hp (show (0 : Raw) ∈ polyDim 6 from zero_mem _)).2
    (by rw [map_zero]; exact h0)
  rw [map_zero] at e
  exact Subtype.ext (he.symm.trans e)

theorem no_smaller_free_kernel {n : ℕ} (hn : n ≤ 6) :
    freeNull ⊓ Label.dim n = ⊥ := by
  apply le_bot_iff.1
  exact (inf_le_inf_left _ (labelDim_mono hn)).trans no_free_kernel.le

/-- The field-equation rank inequality needs no dynamical estimate
through dimension three. -/
theorem free_rank (K : Submodule ℂ Label) {n : ℕ} (hn : n ≤ 6) :
    finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(K ⊓ Label.dim n) := by
  rw [no_smaller_free_kernel hn, finrank_bot]
  exact Nat.zero_le _

#print axioms MassLift.jet0
#print axioms MassLift.value_spin
#print axioms MassLift.value_from_constant
#print axioms MassLift.class_iff
#print axioms MassLift.no_free_kernel
#print axioms MassLift.no_smaller_free_kernel
#print axioms MassLift.free_rank

end MassLift
end
