import XuGap.ActualU2PairWordDeletion
import XuGap.ActualU2OccupiedWedgeAnnihilation
namespace XuGap.ActualU2OccupationCoordinateAction
noncomputable section
open CliffordAlgebra ActualU2PairParticleHole ActualU2ExteriorCAR ActualU2PairWordDeletion ActualU2OccupiedWedgeAnnihilation
variable {p:ℕ}
theorem coordinate_creation_present (i:PairSlot p) (L:List (PairSlot p)) (hi:i∈L):
    cOp i (coordinateWord L)=0 := by
  have hh:=creation_vector_mem_zero (L.map basisVec) (basisVec i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  simpa [cOp,coordinateWord,vectorWedge,List.map_map,Function.comp_def] using hh
theorem coordinate_creation_insert (i:PairSlot p) (L:List (PairSlot p)):
    cOp i (coordinateWord L)=coordinateWord (i::L) := by
  unfold cOp
  rw [creation_apply]
  rfl
theorem coordinate_annihilation_erase (i:PairSlot p) (L:List (PairSlot p)) (hn:L.Nodup) (hi:i∈L):
    ∃ e:ℂ,(e=1 ∨ e= -1) ∧ aOp i (coordinateWord L)=e • coordinateWord (L.erase i) := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons j L ih =>
    have hh:=List.nodup_cons.mp hn
    by_cases hj:j=i
    · subst j
      refine ⟨1,Or.inl rfl,?_⟩
      change contractLeft (LinearMap.proj i) (ExteriorAlgebra.ι ℂ (basisVec i)*coordinateWord L)=1 • coordinateWord ((i::L).erase i)
      rw [contractLeft_ι_mul,coordinate_contract_zero i L hh.1]
      simp [basisVec]
    · have hi':i∈L:=List.mem_cons.mp hi |>.resolve_left (Ne.symm hj)
      obtain ⟨e,he,ha⟩:=ih hh.2 hi'
      refine ⟨-e,?_,?_⟩
      · rcases he with rfl|rfl <;> simp
      · change contractLeft (LinearMap.proj i) (ExteriorAlgebra.ι ℂ (basisVec j)*coordinateWord L)=(-e) • coordinateWord ((j::L).erase i)
        rw [contractLeft_ι_mul]
        have h0:(LinearMap.proj i:Module.Dual ℂ (PVec p)) (basisVec j)=0:=by simp [basisVec,Pi.single_apply,hj,Ne.symm hj]
        rw [h0,zero_smul,zero_sub]
        change -(ExteriorAlgebra.ι ℂ (basisVec j)*aOp i (coordinateWord L))=_
        rw [ha,mul_smul_comm,←neg_smul,List.erase_cons_tail (not_beq_of_ne hj)]
        rfl
theorem centered_coordinate_flip (plus:Fin p→Bool) (i:PairSlot p) (L:List (PairSlot p)) (hn:L.Nodup):
    (plus i.1=true→(partner i∈L→xOp plus i (coordinateWord L)=0) ∧
      (partner i∉L→xOp plus i (coordinateWord L)=pairSign i.2 • coordinateWord (partner i::L))) ∧
    (plus i.1=false→(i∉L→xOp plus i (coordinateWord L)=0) ∧
      (i∈L→∃ e:ℂ,(e=1 ∨ e= -1) ∧ xOp plus i (coordinateWord L)=e • coordinateWord (L.erase i))) := by
  constructor
  · intro h
    simp only [xOp,h,if_true,LinearMap.smul_apply]
    constructor
    · intro hi
      rw [coordinate_creation_present _ _ hi,smul_zero]
    · intro _
      rw [coordinate_creation_insert]
  · intro h
    simp only [xOp,h,Bool.false_eq_true,if_false]
    exact ⟨coordinate_contract_zero i L,coordinate_annihilation_erase i L hn⟩
#print axioms coordinate_creation_present
#print axioms coordinate_creation_insert
#print axioms coordinate_annihilation_erase
#print axioms centered_coordinate_flip
end
end XuGap.ActualU2OccupationCoordinateAction
