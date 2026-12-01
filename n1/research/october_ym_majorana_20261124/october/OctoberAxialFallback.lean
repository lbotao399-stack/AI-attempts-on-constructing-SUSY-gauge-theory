-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Pick

/-! Recovery of frame-tag eligibility and a common branch choice for every patch. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Axial YM.Lattice YM.RG YM.Wilson Finset

theorem recovered_eligible {G : Gauge} (P : Patch) (U : CoverConfig G)
    (C : KernelChoices) (hc : 16 ≤ C.axial_factor) (o : Lattice.Order) :
    ∃ x : P.Points, (x,o) ∈ P.eligible C U := by
  have full : slab P.radius 0 (allAxes o) = box P.radius := by
    ext y
    have covers (i : Axis) : i ∈ allAxes o :=
      List.mem_map.mpr ⟨o.symm i, List.mem_finRange _, o.apply_symm_apply i⟩
    simp [slab_iff, covers]
  have hn : (allAxes o).Nodup := (List.nodup_finRange _).map o.injective
  obtain ⟨root, hroot, bound⟩ :=
    Axial.existence (allAxes o) P.radius 0 U hn (center_box P.radius)
  rw [full] at hroot bound
  refine ⟨⟨root, hroot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [Axial.edge_cost, Axial.face_cost]
  have four : (allAxes o).length = 4 := by simp [allAxes]
  rw [four, card_layers] at bound
  push_cast at bound
  refine bound.trans ?_
  have nonneg := Axial.faces_nonneg (box P.radius) U
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : (4:ℝ)*4 ≤ C.axial_factor) (by positivity)) nonneg

theorem recovered_viable (G : Gauge) (κ : ℝ) (hn : 0 < κ) :
    ∃ C : KernelChoices, C.penalty = κ ∧ ∀ P : Patch, P.Branches C G := by
  obtain ⟨δ, hδ, frames⟩ := RG.frame_unique G
  obtain ⟨ε, hε, predictors⟩ := RG.predictor_unique G
  let C : KernelChoices := ⟨κ, δ, ε, 16, hn, hδ, hε, by norm_num⟩
  refine ⟨C, rfl, fun P => ⟨frames C le_rfl P, predictors C le_rfl P, ?_⟩⟩
  intro U
  obtain ⟨x, hx⟩ := recovered_eligible P U C (le_refl 16) 1
  exact ⟨(x, 1), hx⟩

#print axioms recovered_eligible
#print axioms recovered_viable
end OctoberRecovery
