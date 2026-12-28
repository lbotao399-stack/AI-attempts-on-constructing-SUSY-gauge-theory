import XuGap.ActualU2CenteredDilationWords
import XuGap.ActualU2OccupiedWedgeAnnihilation
set_option maxHeartbeats 3000000
namespace XuGap.ActualU2AugmentedReferenceAux
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2ExteriorCAR ActualU2PairedTopRecursion
open ActualU2OccupiedWedgeAnnihilation ActualU2CenteredDilationWords
variable {p:ℕ}
theorem occupied_coordinate_kills (plus:Fin p→Bool) (L:List (PVec p×PVec p)) (i:PairSlot p)
    (hplus:plus i.1=true→basisVec (partner i)∈Submodule.span ℂ {u:PVec p|u∈flatPairs L})
    (hminus:plus i.1=false→∀ z∈L,z.1 i=0 ∧ z.2 i=0):
    xOp plus i (pairWedge L)=0 := by
  by_cases h:plus i.1=true
  · simp only [xOp,h,if_true,LinearMap.smul_apply]
    unfold cOp
    rw [pairWedge_flat,creation_span_zero _ _ (hplus h),smul_zero]
  · have hf:plus i.1=false:=Bool.eq_false_iff.mpr h
    simp only [xOp,hf,Bool.false_eq_true,if_false]
    unfold aOp
    apply ann_pairWedge_zero
    intro z hz
    change z.1 i=0 ∧ z.2 i=0
    exact hminus hf z hz
theorem supported_auxiliary_row_kills (plus:Fin p→Bool) (L:List (PVec p×PVec p))
    (I:Finset (PairSlot p)) (v:PVec p)
    (hv:∀ i∉I,v i=0)
    (hplus:∀ i∈I,plus i.1=true→basisVec (partner i)∈Submodule.span ℂ {u:PVec p|u∈flatPairs L})
    (hminus:∀ i∈I,plus i.1=false→∀ z∈L,z.1 i=0 ∧ z.2 i=0):
    xLinear plus v (pairWedge L)=0 := by
  unfold xLinear linearOps
  simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi:i∈I
  · rw [occupied_coordinate_kills plus L i (hplus i hi) (hminus i hi),smul_zero]
  · rw [hv i hi,zero_smul]
theorem augmented_arbitrary_centered_rows (plus:Fin p→Bool) (K:List (PVec p×PVec p))
    (I:Finset (PairSlot p)) (L:List (PVec p×PVec p)) (a:ℂ)
    (hL:∀ v∈L,∀ i∉I,v.2 i=0)
    (hplus:∀ i∈I,plus i.1=true→basisVec (partner i)∈Submodule.span ℂ {u:PVec p|u∈flatPairs K})
    (hminus:∀ i∈I,plus i.1=false→∀ z∈K,z.1 i=0∧z.2 i=0):
    orderedXWord plus (L.map (fun v=>a • v.1+v.2)) (pairWedge K)=
      a^L.length • orderedXWord plus (L.map Prod.fst) (pairWedge K) := by
  apply centered_dilation_word
  intro v hv
  exact supported_auxiliary_row_kills plus K I v.2 (hL v hv) hplus hminus
#print axioms occupied_coordinate_kills
#print axioms supported_auxiliary_row_kills
#print axioms augmented_arbitrary_centered_rows
end
end XuGap.ActualU2AugmentedReferenceAux
