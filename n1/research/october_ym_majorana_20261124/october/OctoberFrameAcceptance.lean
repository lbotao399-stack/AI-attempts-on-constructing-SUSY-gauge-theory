-- SPDX-License-Identifier: Apache-2.0
import OctoberAxialSlabAverage

/-! Quantitative bounds on the actual frame tag probabilities in October's patch kernel. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Axial YM.Lattice YM.Wilson YM.RG Finset

theorem eligible_order_count {G : Gauge} (P : Patch) (U : CoverConfig G)
    (C : KernelChoices) (hc : 16 ≤ C.axial_factor) (o : Lattice.Order) :
    Fintype.card P.Points ≤
      4 * (Finset.univ.filter (fun x : P.Points => (x,o) ∈ P.eligible C U)).card := by
  classical
  let bad := fun x : Cover => 16 * ((layers P.radius).card : ℝ) * faces (box P.radius) U <
    edges (box P.radius) (gauge (traveller (allAxes o) U x) U)
  have hb : 4 * (P.sites.filter bad).card ≤ 3 * P.sites.card := by
    have hreal : (4 : ℝ) * (P.sites.filter bad).card ≤ 3 * (P.sites.card : ℝ) :=
      rejected_axial_roots o P.radius U
    exact_mod_cast hreal
  have counts := card_filter_add_card_filter_not (s:=P.sites) bad
  have card : P.sites.card ≤ 4 * (P.sites.filter fun x => ¬bad x).card := by omega
  have attach : (P.sites.attach.filter (fun x : P.Points => ¬bad x.val)).card =
      (P.sites.filter fun x => ¬bad x).card := by
    rw [filter_attach (fun x => ¬bad x) P.sites, card_map, card_attach]
  have sub : P.sites.attach.filter (fun x : P.Points => ¬bad x.val) ⊆
      Finset.univ.filter (fun x : P.Points => (x,o) ∈ P.eligible C U) := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have pass := le_of_not_gt (mem_filter.mp hx).2
    rw [edge_cost, face_cost]
    refine pass.trans ?_
    rw [card_layers]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (faces_nonneg _ _)
  rw [Fintype.card_coe]
  rw [← attach] at card
  exact card.trans (Nat.mul_le_mul_left _ (card_le_card sub))

theorem eligible_tag_count {G : Gauge} (P : Patch) (U : CoverConfig G)
    (C : KernelChoices) (hc : 16 ≤ C.axial_factor) :
    Fintype.card P.FrameTag ≤ 4 * (P.eligible C U).card := by
  classical
  have fiber (o : Lattice.Order) :
      (Finset.univ.filter (fun x : P.Points => (x,o) ∈ P.eligible C U)).card =
      ((P.eligible C U).filter (fun t => t.2 = o)).card := by
    apply card_bij' (fun x _ => (x,o)) (fun t _ => t.1)
    · intro x hx; simp [(mem_filter.mp hx).2]
    · intro t ht
      obtain ⟨ht, ho⟩ := mem_filter.mp ht
      apply mem_filter.mpr
      exact ⟨mem_univ _, by simpa [← ho] using ht⟩
    · intro x _; rfl
    · intro t ht
      exact Prod.ext rfl (mem_filter.mp ht).2.symm
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset Lattice.Order))
    (fun o _ => eligible_order_count P U C hc o)
  simp_rw [fiber] at bound
  rw [← mul_sum, sum_card_fiberwise_eq_card_filter] at bound
  simpa [RG.Patch.FrameTag, Nat.mul_comm] using bound

theorem frame_mass_uniform_upper {G : Gauge} (P : Patch) (U : CoverConfig G)
    (C : KernelChoices) (hc : 16 ≤ C.axial_factor) (t : P.FrameTag) :
    P.frameMass C U t ≤ 4 / (Fintype.card P.FrameTag : ℝ) := by
  classical
  have pos : 0 < (Fintype.card P.FrameTag : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (Fintype.card P.FrameTag : ℝ) ≤ 4 * ((P.eligible C U).card : ℝ) := by
    exact_mod_cast eligible_tag_count P U C hc
  unfold Patch.frameMass
  split
  · rw [inv_eq_one_div]
    gcongr
    norm_num
  split
  · have ep : (0 : ℝ) < (P.eligible C U).card := by linarith
    rw [inv_eq_one_div, div_le_div_iff₀ ep pos]
    simpa using h
  · positivity

#print axioms eligible_order_count
#print axioms eligible_tag_count
#print axioms frame_mass_uniform_upper
end OctoberRecovery
