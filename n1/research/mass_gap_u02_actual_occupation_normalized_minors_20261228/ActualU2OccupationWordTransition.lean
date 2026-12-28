import XuGap.ActualU2OccupationCoordinateAction
import Mathlib.Data.List.Nodup
namespace XuGap.ActualU2OccupationWordTransition
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2ExteriorCAR ActualU2PairWordDeletion ActualU2OccupationCoordinateAction
variable {p:ℕ}
def occupationFlip (plus:Fin p→Bool) (i:PairSlot p) (S:Finset (PairSlot p)):Finset (PairSlot p) :=
  if plus i.1 then insert (partner i) S else S.erase i
def occupationAllowed (plus:Fin p→Bool) (i:PairSlot p) (S:Finset (PairSlot p)):Prop :=
  if plus i.1 then partner i∉S else i∈S
instance occupationAllowedDecidable (plus:Fin p→Bool) (i:PairSlot p) (S:Finset (PairSlot p)):Decidable (occupationAllowed plus i S) := by
  unfold occupationAllowed
  split_ifs <;> infer_instance
def occupationTransition (plus:Fin p→Bool) : List (PairSlot p) → (S:Finset (PairSlot p))→Option (Finset (PairSlot p))
  | [], S=>some S
  | i::L,S=>(occupationTransition plus L S).bind fun A=>if occupationAllowed plus i A then some (occupationFlip plus i A) else none
def xCoordinateWord (plus:Fin p→Bool) (L:List (PairSlot p)):PEnd p:=(L.map (xOp plus)).prod
theorem unitSign_mul (a b:ℂ) (ha:a=1∨a= -1) (hb:b=1∨b= -1):a*b=1∨a*b= -1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num
theorem xCoordinate_one_transition (plus:Fin p→Bool) (i:PairSlot p) (L:List (PairSlot p)) (hn:L.Nodup):
    if occupationAllowed plus i L.toFinset then
      ∃ M:List (PairSlot p),∃ e:ℂ,M.Nodup ∧ M.toFinset=occupationFlip plus i L.toFinset ∧
        (e=1∨e= -1) ∧ xOp plus i (coordinateWord L)=e • coordinateWord M
    else xOp plus i (coordinateWord L)=0 := by
  have hh:=centered_coordinate_flip plus i L hn
  by_cases hp:plus i.1=true
  · simp only [occupationAllowed,occupationFlip,hp,if_true,List.mem_toFinset]
    by_cases hi:partner i∈L
    · rw [if_neg (not_not.mpr hi)]
      exact (hh.1 hp).1 hi
    · rw [if_pos hi]
      refine ⟨partner i::L,pairSign i.2,List.nodup_cons.mpr ⟨hi,hn⟩,by simp,?_,(hh.1 hp).2 hi⟩
      rcases i with ⟨a,b⟩
      fin_cases b <;> simp [pairSign]
  · have hf:plus i.1=false:=Bool.eq_false_iff.mpr hp
    simp only [occupationAllowed,occupationFlip,hf,Bool.false_eq_true,if_false,List.mem_toFinset]
    by_cases hi:i∈L
    · rw [if_pos hi]
      obtain ⟨e,he,hv⟩:=(hh.2 hf).2 hi
      exact ⟨L.erase i,e,hn.erase i,by ext j; simp [hn.mem_erase_iff],he,hv⟩
    · rw [if_neg hi]
      exact (hh.2 hf).1 hi
theorem xCoordinate_transition (plus:Fin p→Bool) (V L:List (PairSlot p)) (hn:L.Nodup):
    match occupationTransition plus V L.toFinset with
    | none => xCoordinateWord plus V (coordinateWord L)=0
    | some S => ∃ M:List (PairSlot p),∃ e:ℂ,M.Nodup ∧ M.toFinset=S ∧
        (e=1∨e= -1) ∧ xCoordinateWord plus V (coordinateWord L)=e • coordinateWord M := by
  induction V with
  | nil =>
    exact ⟨L,1,hn,rfl,Or.inl rfl,by simp [xCoordinateWord]⟩
  | cons i V ih =>
    cases he:occupationTransition plus V L.toFinset with
    | none =>
      rw [he] at ih
      simp only [occupationTransition,he,Option.bind_none]
      change xCoordinateWord plus V (coordinateWord L)=0 at ih
      change xOp plus i (xCoordinateWord plus V (coordinateWord L))=0
      rw [ih,map_zero]
    | some S =>
      rw [he] at ih
      simp only [occupationTransition,he,Option.bind]
      change ∃ M:List (PairSlot p),∃ e:ℂ,M.Nodup∧M.toFinset=S∧(e=1∨e= -1)∧
        xCoordinateWord plus V (coordinateWord L)=e • coordinateWord M at ih
      obtain ⟨M,e,hM,hS,he0,hword⟩:=ih
      have hi:=xCoordinate_one_transition plus i M hM
      rw [hS] at hi
      by_cases ha:occupationAllowed plus i S
      · rw [if_pos ha] at hi⊢
        obtain ⟨N,d,hN,hNS,hd,hw⟩:=hi
        change ∃ N:List (PairSlot p),∃ z:ℂ,N.Nodup∧N.toFinset=occupationFlip plus i S∧
          (z=1∨z= -1)∧xOp plus i (xCoordinateWord plus V (coordinateWord L))=z • coordinateWord N
        refine ⟨N,e*d,hN,hNS,unitSign_mul e d he0 hd,?_⟩
        rw [hword,map_smul,hw,smul_smul]
      · rw [if_neg ha] at hi⊢
        change xOp plus i (xCoordinateWord plus V (coordinateWord L))=0
        rw [hword,map_smul,hi,smul_zero]
#print axioms unitSign_mul
#print axioms xCoordinate_one_transition
#print axioms xCoordinate_transition
end
end XuGap.ActualU2OccupationWordTransition
