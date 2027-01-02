import Su2Spatial.VacuumBounds

/-! A common one-link neighborhood for every plaquette of every spatial
box. Its Haar probability stays strictly positive at fixed coupling. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open ActualU1GaugeContinuityU01 Torus

theorem weight_continuous (β : ℝ) :
    Continuous (fun u : SU2 => plaquetteWeight β (fundamental u)) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (traceReal_continuous.comp fundamental_continuous))).mul
      (collar_continuous.comp fundamental_continuous)

theorem weight_ceiling (β : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : SU2, plaquetteWeight β (fundamental u) ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (weight_continuous β).continuousOn
  exact ⟨max 1 M,le_max_left _ _,fun u =>
    le_trans (hM (Set.mem_image_of_mem _ (Set.mem_univ u))) (le_max_right _ _)⟩

theorem weight_floor (β : ℝ) :
    ∃ (c : ℝ) (D : Set SU2), 0 < c ∧ c ≤ 1 ∧ IsOpen D ∧ (1 : SU2) ∈ D ∧
      ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, ∀ z ∈ D,
        c ≤ plaquetteWeight β (fundamental (u * v * w⁻¹ * z⁻¹)) := by
  let f := fun p : (SU2 × SU2) × SU2 × SU2 =>
    plaquetteWeight β (fundamental (p.1.1 * p.1.2 * p.2.1⁻¹ * p.2.2⁻¹))
  have hf : Continuous f := (weight_continuous β).comp
    (((continuous_fst.fst.mul continuous_fst.snd).mul
      continuous_snd.fst.inv).mul continuous_snd.snd.inv)
  have hp : 0 < f ((1,1),(1,1)) := by
    dsimp only [f]
    rw [one_mul,inv_one,mul_one,mul_one]
    exact mul_pos (Real.exp_pos _) collar_at_one
  let c := min (f ((1,1),(1,1))/2) 1
  have hc : c < f ((1,1),(1,1)) := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hp)
  have h : {p | c < f p} ∈ 𝓝 ((1,1),(1,1)) :=
    (isOpen_lt continuous_const hf).mem_nhds hc
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨D₁,h₁,D₂,h₂,g⟩ := mem_nhds_prod_iff.mp hA
  obtain ⟨D₃,h₃,D₄,h₄,l⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨D,hD,ho,he⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem h₁ h₂) (inter_mem h₃ h₄))
  refine ⟨c,D,lt_min (half_pos hp) zero_lt_one,min_le_right _ _,ho,he,?_⟩
  intro u hu v hv w hw z hz
  exact le_of_lt (show c < f ((u,v),(w,z)) from hAB
    ⟨g ⟨(hD hu).1.1,(hD hv).1.2⟩,l ⟨(hD hw).2.1,(hD hz).2.2⟩⟩)

theorem sites_count (n : Shape) : Fintype.card (Site n) = n.space^3*n.time := by
  simp only [Site,Fintype.card_prod,Fintype.card_fin]
  ring

theorem links_count (n : Shape) : Fintype.card (Link n) = 4 * Fintype.card (Site n) := by
  unfold Link
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm]

end Thermal.Su2Construction
end
