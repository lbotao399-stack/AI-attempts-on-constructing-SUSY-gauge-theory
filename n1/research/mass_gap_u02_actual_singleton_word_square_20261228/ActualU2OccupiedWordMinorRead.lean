import XuGap.ActualU2OccupationFunctionalSupport
import XuGap.ActualU2OccupationCoordinateAction
import Mathlib.Data.Finset.Dedup
namespace XuGap.ActualU2OccupiedWordMinorRead
noncomputable section
open scoped BigOperators
open CliffordAlgebra ActualU2PairParticleHole ActualU2PairWordDeletion ActualU2OccupationCoordinateBra
open ActualU2OccupationWordTransition ActualU2OccupationFunctionalSupport ActualU2OccupationCoordinateAction
variable {p K R:ℕ}
theorem coordinateWord_repeated_zero (L:List (PairSlot p)) (h:¬L.Nodup):coordinateWord L=0 := by
  induction L with
  | nil => exact False.elim (h List.nodup_nil)
  | cons i L ih =>
    by_cases hi:i∈L
    · rw [←coordinate_creation_insert,coordinate_creation_present _ _ hi]
    · have htail:¬L.Nodup:=fun hL=>h (List.nodup_cons.mpr ⟨hi,hL⟩)
      change ExteriorAlgebra.ι ℂ (basisVec i)*coordinateWord L=0
      rw [ih htail,mul_zero]
theorem occupation_lhom_ext (F G:PFock p→ₗ[ℂ]ℂ)
    (h:∀ L:List (PairSlot p),F (coordinateWord L)=G (coordinateWord L)):F=G := by
  apply ExteriorAlgebra.lhom_ext
  intro d
  apply AlternatingMap.coe_multilinearMap_injective
  apply Basis.ext_multilinear (Pi.basisFun ℂ (PairSlot p))
  intro f
  simp only [AlternatingMap.coe_multilinearMap,LinearMap.compAlternatingMap_apply,Pi.basisFun_apply]
  have hh:=h (List.ofFn f)
  rw [coordinateWord_as_wedge] at hh
  have he:(List.ofFn f).length=d:=List.length_ofFn
  have hw:ExteriorAlgebra.ιMulti ℂ (List.ofFn f).length (fun i=>basisVec ((List.ofFn f).get i))=
      ExteriorAlgebra.ιMulti ℂ d (fun i=>basisVec (f i)) := by
    rw [ExteriorAlgebra.ιMulti_apply,ExteriorAlgebra.ιMulti_apply]
    have h1:(List.ofFn fun i : Fin (List.ofFn f).length=>ExteriorAlgebra.ι ℂ (basisVec ((List.ofFn f).get i)))=
      (List.ofFn f).map (fun i=>ExteriorAlgebra.ι ℂ (basisVec i)) := by
      rw [List.map_ofFn]
      simp [Function.comp_def,List.get_ofFn]
    rw [h1,List.map_ofFn]
    rfl
  rw [hw] at hh
  exact hh
def occupiedCoordinateRead (plus:Fin p→Bool) (V:List (PairSlot p)) (S:Finset (PairSlot p))
    (e:Fin K≃↥S):PFock p→ₗ[ℂ]ℂ :=
  (occupationBra S e).comp (xCoordinateWord plus V)
theorem occupation_read_wrong_initial (plus:Fin p→Bool) (V:List (PairSlot p)) (S T:Finset (PairSlot p))
    (e:Fin K≃↥S) (h:occupationTransition plus V T=some S) (L:List (PairSlot p)) (hn:L.Nodup) (hL:L.toFinset≠T):
    occupiedCoordinateRead plus V S e (coordinateWord L)=0 := by
  have hh:=xCoordinate_transition plus V L hn
  unfold occupiedCoordinateRead
  rw [LinearMap.comp_apply]
  cases he:occupationTransition plus V L.toFinset with
  | none =>
    rw [he] at hh
    rw [hh,map_zero]
  | some A =>
    rw [he] at hh
    obtain ⟨M,a,hM,hA,ha,hw⟩:=hh
    rw [hw,map_smul]
    have hneq:M.toFinset≠S := by
      intro heq
      have hAS:A=S:=hA.symm.trans heq
      rw [hAS] at he
      exact hL (successful_transition_injective plus V _ _ _ he h)
    rw [occupation_bra_wrong_set S e M hM hneq,smul_zero]
theorem occupation_word_minor_read_unit (plus:Fin p→Bool) (V:List (PairSlot p)) (S T:Finset (PairSlot p))
    (e:Fin K≃↥S) (f:Fin R≃↥T) (h:occupationTransition plus V T=some S):
    ∃ a:ℂ,(a=1∨a= -1)∧occupiedCoordinateRead plus V S e=a • occupationBra T f := by
  let L0:=T.toList
  have hN:L0.Nodup:=Finset.nodup_toList _
  have hT:L0.toFinset=T:=Finset.toList_toFinset _
  have hh:=xCoordinate_transition plus V L0 hN
  rw [hT,h] at hh
  obtain ⟨M,b,hM,hS,hb,hw⟩:=hh
  have hF:occupiedCoordinateRead plus V S e (coordinateWord L0)=1∨
      occupiedCoordinateRead plus V S e (coordinateWord L0)= -1 := by
    unfold occupiedCoordinateRead
    rw [LinearMap.comp_apply,hw,map_smul]
    rcases hb with rfl|rfl <;>
      rcases occupation_bra_matched_unit S e M hM hS with h1|h1 <;> simp [h1]
  have hG:=occupation_bra_matched_unit T f L0 hN hT
  have hex:∃ a:ℂ,(a=1∨a= -1)∧occupiedCoordinateRead plus V S e (coordinateWord L0)=
      a • occupationBra T f (coordinateWord L0) := by
    rcases hF with hF|hF <;> rcases hG with hG|hG
    · exact ⟨1,Or.inl rfl,by simp [hF,hG]⟩
    · exact ⟨-1,Or.inr rfl,by simp [hF,hG]⟩
    · exact ⟨-1,Or.inr rfl,by simp [hF,hG]⟩
    · exact ⟨1,Or.inl rfl,by simp [hF,hG]⟩
  obtain ⟨a,ha,he⟩:=hex
  refine ⟨a,ha,?_⟩
  apply occupation_lhom_ext
  intro L
  rw [LinearMap.smul_apply]
  by_cases hL:L.Nodup
  · by_cases hset:L.toFinset=T
    · have hp:L.Perm L0 := by
        exact List.perm_of_nodup_nodup_toFinset_eq hL hN (hset.trans hT.symm)
      obtain ⟨d,hd,hw⟩:=coordinateWord_perm_sign L L0 hp
      rw [hw,map_smul,map_smul,he,smul_smul,smul_smul,mul_comm d a]
    · rw [occupation_read_wrong_initial plus V S T e h L hL hset,occupation_bra_wrong_set T f L hL hset,smul_zero]
  · rw [coordinateWord_repeated_zero L hL,map_zero,map_zero,smul_zero]
#print axioms coordinateWord_repeated_zero
#print axioms occupation_lhom_ext
#print axioms occupation_read_wrong_initial
#print axioms occupation_word_minor_read_unit
end
end XuGap.ActualU2OccupiedWordMinorRead
