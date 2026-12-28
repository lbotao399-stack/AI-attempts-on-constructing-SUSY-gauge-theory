import XuGap.ActualU2OccupationCoordinateBra
import XuGap.ActualU2OccupationWordTransition
namespace XuGap.ActualU2OccupationFunctionalSupport
noncomputable section
open scoped BigOperators
open CliffordAlgebra ActualU2PairParticleHole ActualU2PairWordDeletion ActualU2OccupationCoordinateBra
open ActualU2OccupationWordTransition ActualU2ExteriorCAR
variable {p:ℕ}
theorem coordinateWord_perm_sign (L M:List (PairSlot p)) (h:L.Perm M):
    ∃ e:ℂ,(e=1∨e= -1) ∧ coordinateWord L=e • coordinateWord M := by
  induction h with
  | nil => exact ⟨1,Or.inl rfl,by simp⟩
  | cons i h ih =>
    obtain ⟨e,he,hh⟩:=ih
    refine ⟨e,he,?_⟩
    simp only [coordinateWord,List.map_cons,List.prod_cons] at hh⊢
    rw [hh,mul_smul_comm]
  | swap i j L =>
    refine ⟨-1,Or.inr rfl,?_⟩
    have hh:=eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) (basisVec j) (basisVec i))
    change ExteriorAlgebra.ι ℂ (basisVec j)*(ExteriorAlgebra.ι ℂ (basisVec i)*coordinateWord L)=
      (-1:ℂ) • (ExteriorAlgebra.ι ℂ (basisVec i)*(ExteriorAlgebra.ι ℂ (basisVec j)*coordinateWord L))
    rw [←mul_assoc,hh,neg_mul,mul_assoc,neg_one_smul]
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨a,ha,he⟩:=ih1
    obtain ⟨b,hb,hf⟩:=ih2
    refine ⟨a*b,unitSign_mul a b ha hb,?_⟩
    rw [he,hf,smul_smul]
theorem occupationFlip_injective_on (plus:Fin p→Bool) (i:PairSlot p)
    (S T:Finset (PairSlot p)) (hs:occupationAllowed plus i S) (ht:occupationAllowed plus i T)
    (he:occupationFlip plus i S=occupationFlip plus i T):S=T := by
  by_cases h:plus i.1=true
  · simp only [occupationAllowed,occupationFlip,h,if_true] at hs ht he
    have hh:=congrArg (fun A:Finset (PairSlot p)=>A.erase (partner i)) he
    simpa [Finset.erase_insert,hs,ht] using hh
  · have hf:plus i.1=false:=Bool.eq_false_iff.mpr h
    simp only [occupationAllowed,occupationFlip,hf,Bool.false_eq_true,if_false] at hs ht he
    have hh:=congrArg (fun A:Finset (PairSlot p)=>insert i A) he
    simpa [Finset.insert_erase hs,Finset.insert_erase ht] using hh
theorem successful_transition_injective (plus:Fin p→Bool) (V:List (PairSlot p))
    (S T R:Finset (PairSlot p)) (hs:occupationTransition plus V S=some R)
    (ht:occupationTransition plus V T=some R):S=T := by
  induction V generalizing R with
  | nil =>
    change some S=some R at hs
    change some T=some R at ht
    exact Option.some.inj (hs.trans ht.symm)
  | cons i V ih =>
    cases hS:occupationTransition plus V S with
    | none => simp [occupationTransition,hS] at hs
    | some A =>
      cases hT:occupationTransition plus V T with
      | none => simp [occupationTransition,hT] at ht
      | some B =>
        by_cases ha:occupationAllowed plus i A
        · by_cases hb:occupationAllowed plus i B
          · simp [occupationTransition,hS,hT,ha,hb] at hs ht
            have hab:=occupationFlip_injective_on plus i A B ha hb (hs.trans ht.symm)
            subst B
            exact ih _ hS hT
          · simp [occupationTransition,hT,hb] at ht
        · simp [occupationTransition,hS,ha] at hs
#print axioms coordinateWord_perm_sign
#print axioms occupationFlip_injective_on
#print axioms successful_transition_injective
end
end XuGap.ActualU2OccupationFunctionalSupport
