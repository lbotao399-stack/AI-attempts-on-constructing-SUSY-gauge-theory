import VisibleModes.VisibleStrict

/-! Three independent placements per side of a charged pair.
Cancel any one deterministic scalar functional per label. The
common diagonal pair value is unchanged. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

theorem visible_free_vector {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix J I ℂ) (h : Fintype.card J < Fintype.card I) :
    ∃ v : I → ℂ, M *ᵥ v = 0 ∧ rowMetric v v = 1 := by
  have hr := Matrix.rank_le_card_height M
  have d := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at d
  have hn : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro e
    rw [e,finrank_bot,add_zero] at d
    exact (not_le_of_gt h) (d.symm.le.trans hr)
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨z,_,hz⟩ := unit_scale ne
  have e : M *ᵥ v = 0 := hv
  exact ⟨z • v,by rw [Matrix.mulVec_smul,e,smul_zero],hz⟩

theorem visible_each {I : Type} [Fintype I] (v : Test I)
    (h : rowMetric v v = 1) (i : I) : ‖v i‖ ≤ 1 := by
  have e : rowPower v = 1 := by
    apply Complex.ofReal_injective
    rw [rowPower_inner,h,Complex.ofReal_one]
  have a : ‖v i‖^2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq,← e]
    exact Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  nlinarith

theorem visible_three (p q : Fin 3 → ℂ) :
    ∃ v : Fin 3 → ℂ, p ⬝ᵥ v = 0 ∧ q ⬝ᵥ conjugated v = 0 ∧
      v ⬝ᵥ conjugated v = 1 ∧ (∀ i, ‖v i‖ ≤ 1) := by
  let M : Matrix (Fin 2) (Fin 3) ℂ := ![p,conjugated q]
  obtain ⟨v,h,e⟩ := visible_free_vector M (by simp)
  have hp : p ⬝ᵥ v = 0 := congrFun h 0
  have hq : conjugated q ⬝ᵥ v = 0 := congrFun h 1
  have h' : rowMetric (conjugated v) (conjugated q) = 0 := by
    rw [rowMetric,conjugated_twice]
    have u := congrArg (starRingEnd ℂ) hq
    rw [RingHom.map_dotProduct,map_zero] at u
    rw [dotProduct_comm]
    simpa only [conjugated_twice] using (show conjugated (conjugated q) ⬝ᵥ conjugated v = 0 from u)
  refine ⟨v,hp,?_,e,visible_each v e⟩
  rw [dotProduct_comm]
  simpa only [rowMetric,conjugated_twice] using h'

#print axioms XuGap.visible_free_vector
#print axioms XuGap.visible_each
#print axioms XuGap.visible_three
end XuGap
