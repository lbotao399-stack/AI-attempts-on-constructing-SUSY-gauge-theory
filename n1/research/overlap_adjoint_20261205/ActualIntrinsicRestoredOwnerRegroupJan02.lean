import ActualIntrinsicRestoredOwnerEmissionJan02
import ActualOldOuterCompletedEvenRestoreOrder432
import Mathlib.Data.List.Nodup

/-! Original owner-local factor partition. The finite list of numbered
occurrences is exactly the old flagged roster followed by actual
omitted correction copies (in the old equivFin order). Filtering this
list by the ORIGINAL restored owner is a permutation, retaining all
multiplicities. The old total-even theorem is invoked only on already
outer-completed banks. The new support is not used in the partition. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section

theorem actualOwnerFilterCountJan02 {A B:Type*}[DecidableEq A][DecidableEq B]
    (f:A→B)(xs:List A)(os:List B)(a:A):
    (os.flatMap fun b=>xs.filter (fun x=>decide (f x=b))).count a=
      os.count (f a)*xs.count a:=by
  induction os with
  | nil=>simp
  | cons b os ih=>
    simp only [List.flatMap_cons,List.count_append,ih]
    by_cases h:f a=b
    · subst b
      rw [List.count_filter (by simp),List.count_cons_self]
      rw [Nat.add_mul,one_mul,Nat.add_comm]
    · have hz:(xs.filter (fun x=>decide (f x=b))).count a=0:=by
        apply List.count_eq_zero_of_not_mem
        simp [h]
      rw [hz,List.count_cons_of_ne (Ne.symm h),zero_add]

theorem actualOwnerFilterPermJan02 {A B:Type*}[DecidableEq A][DecidableEq B]
    (f:A→B)(xs:List A)(os:List B)(hn:os.Nodup)(hm:∀a,f a∈os):
    (os.flatMap fun b=>xs.filter (fun x=>decide (f x=b))).Perm xs:=by
  apply List.perm_iff_count.mpr
  intro a
  rw [actualOwnerFilterCountJan02,hn.count_eq_one_of_mem (hm a),one_mul]

section BankProduct
variable {E O:Type*}[Fintype E][LinearOrder E][Fintype O][LinearOrder O]
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=O)
variable (odd:E→Bool)

theorem actualOwnerBankUnitLeftJan02(F:Bank):
    actualEvaluatedExternalProduct odd actualFullBankUnit F=F:=by
  classical
  funext I
  unfold actualEvaluatedExternalProduct
  rw [Finset.sum_eq_single (∅:Finset E)]
  · rw [Finset.sum_eq_single I]
    · simp [actualFullBankUnit,actualExternalProductSign,actualExternalCrossCount]
    · intro J _ hJ
      simp [hJ]
    · simp
  · intro J _ hJ
    simp [actualFullBankUnit,hJ]
  · simp

theorem actualOwnerBankAppendJan02(xs ys:List Bank):
    actualFullBankOrderedProd odd (xs++ys)=
      actualEvaluatedExternalProduct odd (actualFullBankOrderedProd odd xs)
        (actualFullBankOrderedProd odd ys):=by
  induction xs with
  | nil=>simp [actualFullBankOrderedProd,actualOwnerBankUnitLeftJan02]
  | cons x xs ih=>
    simp only [List.cons_append,actualFullBankOrderedProd,ih]
    rw [actualOldExternalBankAssoc432]

theorem actualOwnerBankFlattenJan02(xs:List (List Bank)):
    actualFullBankOrderedProd odd xs.flatten=
      actualFullBankOrderedProd odd (xs.map (actualFullBankOrderedProd odd)):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.flatten_cons,List.map_cons,actualFullBankOrderedProd,
      actualOwnerBankAppendJan02,ih]

theorem actualOwnerBankScaleJan02(c d:ℂ)(F G:Bank):
    actualEvaluatedExternalProduct odd (fun I=>c•F I) (fun I=>d•G I)=
      fun I=>(c*d)•actualEvaluatedExternalProduct odd F G I:=by
  classical
  funext I
  unfold actualEvaluatedExternalProduct
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  split <;> simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,mul_comm,mul_left_comm]

theorem actualOwnerBankListScaleJan02 {A:Type*}(xs:List A)(c:A→ℂ)(B:A→Bank):
    actualFullBankOrderedProd odd (xs.map (fun a I=>c a•B a I))=
      fun I=>(xs.map c).prod•actualFullBankOrderedProd odd (xs.map B) I:=by
  induction xs with
  | nil=>simp [actualFullBankOrderedProd]
  | cons a xs ih=>
    simp only [List.map_cons,List.prod_cons,actualFullBankOrderedProd,ih,
      actualOwnerBankScaleJan02]

end BankProduct

variable {Site Label Mark Out:Type*}
 [DecidableEq Site][Fintype Label][DecidableEq Label]
 [Fintype Mark][LinearOrder Mark][Fintype Out][LinearOrder Out]
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=Mark)(Out:=Out)
variable (Γ:Label→Activity)(F:Finset Label){H:ℕ}
local notation "Flag"=>ActualSelectedFlaggedFull Γ F
local notation "Reg"=>actualFullOmittedRegular Γ F (H:=H)
local notation "B"=>fun (f:Flag)=>(Γ f.val).X
local notation "C"=>fun (r:Reg)=>actualFullRegularRootedSupport Γ r.val
variable (mult:Reg→ℕ)
local notation "Occ"=>Occurrence B C mult
local notation "Owner"=>RestoredOwner B C mult

def actualIntrinsicAllOldRestoreOccurrencesJan02:List Occ:=by
  classical
  exact ((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.attach).map
      (fun f=>Sum.inl ⟨f.val,Finset.mem_toList.mp f.property⟩) ++
    (List.ofFn fun i:Fin (Fintype.card Reg)=>
      let r:Reg:=(Fintype.equivFin Reg).symm i
      List.ofFn fun j:Fin (omittedMultiplicity B C mult r)=>
        (Sum.inr ⟨r,j⟩:Occ)).flatten

theorem actualIntrinsicOwnerOldOccurrenceFilterJan02(A:Owner):
    actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult A=
      (actualIntrinsicAllOldRestoreOccurrencesJan02 Γ F mult).filter
        (fun o=>decide (restoredOwner B C mult o=A)):=rfl

/-- Exact occurrence-list partition, not just equality of support sets.
Numbered corrections appearing m times remain m list entries. -/
theorem actualIntrinsicAllOwnersOccurrencePermJan02
    (owners:List Owner)(hn:owners.Nodup)(hm:∀o:Occ,restoredOwner B C mult o∈owners):
    (owners.flatMap (actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult)).Perm
      (actualIntrinsicAllOldRestoreOccurrencesJan02 Γ F mult):=by
  classical
  -- The counting proof needs completeness only on the image. Every
  -- original owner has an occurrence by the original true flag theorem.
  have hAll:∀A:Owner,A∈owners:=by
    intro A
    obtain ⟨f,hf⟩:=actualRestoredOwnerHasFlag B C mult A
    rw [←hf]
    exact hm (.inl f)
  simp_rw [actualIntrinsicOwnerOldOccurrenceFilterJan02]
  exact actualOwnerFilterPermJan02 (restoredOwner B C mult) _ owners hn hm

/-- Original full restored bank is the very same all-occurrence list
mapped to actual factor banks, with the original whole multiplicity
divisor. In particular the omitted count did not replace repeats
by one support record. -/
theorem actualIntrinsicAllRestoreOccurrenceBankJan02(odd:Mark→Bool)(I:Finset Mark):
    actualFullRestoredPackingBank Γ F odd mult I=
      (∏r:Reg,((mult r).factorial:ℂ)⁻¹) •
        actualFullBankOrderedProd odd
          ((actualIntrinsicAllOldRestoreOccurrencesJan02 Γ F mult).map
            (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd)) I:=by
  classical
  unfold actualFullRestoredPackingBank actualIntrinsicAllOldRestoreOccurrencesJan02
  simp only [List.map_append,List.map_map,List.map_flatten,List.map_ofFn]
  congr 1
  congr 1
  · simp [actualIntrinsicOwnerOccurrenceBankJan02,Function.comp_def]
  · congr 1
    funext i
    dsimp only
    rw [show omittedMultiplicity B C mult ((Fintype.equivFin Reg).symm i)=
        mult ((Fintype.equivFin Reg).symm i) from
      actualIntrinsicOmittedMultiplicityJan02 Γ F mult _]
    simp [actualIntrinsicOwnerOccurrenceBankJan02,List.ofFn_const]

/-- A positive omitted multiplicity has a canonical old owner,
represented by its numbered copy zero. Repeated copies are already
in that same original owner by the strict original donor. -/
noncomputable def actualIntrinsicPositiveOmittedOwnerJan02
    (r:{r:Reg//mult r≠0}):Owner:=
  restoredOwner B C mult (.inr ⟨r.val,⟨0,by
    rw [actualIntrinsicOmittedMultiplicityJan02 Γ F mult]
    exact Nat.pos_of_ne_zero r.property⟩⟩)

theorem actualIntrinsicOwnerOmittedRosterPositiveJan02(A:Owner)(r:Reg):
    r∈actualIntrinsicOwnerOmittedRosterJan02 Γ F mult A↔
      ∃h:mult r≠0,actualIntrinsicPositiveOmittedOwnerJan02 Γ F mult ⟨r,h⟩=A:=by
  classical
  constructor
  · intro hr
    obtain ⟨i,hi⟩:=(Finset.mem_filter.mp hr).2
    have hp:mult r≠0:=by
      have h:=i.isLt
      rw [actualIntrinsicOmittedMultiplicityJan02 Γ F mult] at h
      omega
    refine ⟨hp,?_⟩
    unfold actualIntrinsicPositiveOmittedOwnerJan02
    exact (actualRepeatedCorrectionOneOwner B C mult _ ⟨r,i⟩ rfl).trans hi
  · rintro ⟨hp,ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨0,by
      rw [actualIntrinsicOmittedMultiplicityJan02 Γ F mult]
      exact Nat.pos_of_ne_zero hp⟩,ha⟩

/-- No new correction factorial: the product over all actual old
owners is the old full packing divisor, with multiplicity-zero
indices contributing 0!⁻¹=1. -/
theorem actualIntrinsicOwnerDivisorProductJan02 [Fintype Owner]:
    (∏A:Owner,actualIntrinsicOwnerOriginalDivisorJan02 Γ F mult A)=
      ∏r:Reg,((mult r).factorial:ℂ)⁻¹:=by
  classical
  let R:Finset Reg:=Finset.univ.filter (fun r=>mult r≠0)
  -- Avoid needing an owner in the empty flagged packing: the
  -- absent-owner case has no omitted r, so no factors.
  by_cases hn:Nonempty Owner
  · let key:Reg→Owner:=fun r=>if h:mult r≠0 then
      actualIntrinsicPositiveOmittedOwnerJan02 Γ F mult ⟨r,h⟩ else
        Classical.choice hn
    have hr:∀A:Owner,actualIntrinsicOwnerOmittedRosterJan02 Γ F mult A=
        R.filter (fun r=>key r=A):=by
      intro A
      ext r
      rw [actualIntrinsicOwnerOmittedRosterPositiveJan02]
      by_cases h:mult r≠0 <;> simp [R,key,h]
    simp only [actualIntrinsicOwnerOriginalDivisorJan02,hr]
    rw [Finset.prod_fiberwise R key]
    symm
    exact actualCorrectionActiveFactorialJan02 mult
  · have hz:∀r:Reg,mult r=0:=by
      intro r
      by_contra h
      exact hn ⟨actualIntrinsicPositiveOmittedOwnerJan02 Γ F mult ⟨r,h⟩⟩
    haveI:IsEmpty Owner:=not_nonempty_iff.mp hn
    simp [hz]

/-- Already outer-completed total-even bank permission is the original
one; neither raw CAR letters nor pre-Wick factors are permuted. -/
theorem actualIntrinsicAllRestoreOwnerOrderJan02(odd:Mark→Bool)
    (owners:List Owner)(hn:owners.Nodup)(hm:∀o:Occ,restoredOwner B C mult o∈owners)
    (hEven:∀o:Occ,actualOldEvenTotalBank432 odd
      (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd o))(I:Finset Mark):
    actualFullRestoredPackingBank Γ F odd mult I=
      (∏r:Reg,((mult r).factorial:ℂ)⁻¹) •
        actualFullBankOrderedProd odd
          ((owners.flatMap (actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult)).map
            (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd)) I:=by
  rw [actualIntrinsicAllRestoreOccurrenceBankJan02]
  have hp:((owners.flatMap (actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult)).map
      (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd)).Perm
      ((actualIntrinsicAllOldRestoreOccurrencesJan02 Γ F mult).map
      (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd)):=
    (actualIntrinsicAllOwnersOccurrencePermJan02 Γ F mult owners hn hm).map _
  rw [actualOldFullBankOrderedProdPerm432 odd _ _ hp
    (fun A hA=>by
      obtain ⟨o,_,rfl⟩:=List.mem_map.mp hA
      exact hEven o)]

/-- Actual full original restored bank equals the product of its old
owner-local emitted banks at every external subset. This closes the
old ordered product and its divisor ledger; outgoing support inflation
does not enter this equality at all. -/
theorem actualIntrinsicRestoredOwnerProductJan02 [Fintype Owner](odd:Mark→Bool)
    (hEven:∀o:Occ,actualOldEvenTotalBank432 odd
      (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd o))(I:Finset Mark):
    actualFullRestoredPackingBank Γ F odd mult I=
      actualFullBankOrderedProd odd
        ((Finset.univ:Finset Owner).toList.map
          (fun A=>actualIntrinsicOwnerEmittedBankJan02 Γ F mult A odd)) I:=by
  classical
  let owners:List Owner:=(Finset.univ:Finset Owner).toList
  have hOrder:=actualIntrinsicAllRestoreOwnerOrderJan02 Γ F mult odd owners
    (Finset.nodup_toList _) (fun _=>Finset.mem_toList.mpr (Finset.mem_univ _)) hEven I
  rw [hOrder]
  have hFlat:((owners.flatMap (actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult)).map
      (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd))=
      (owners.map fun A=>(actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult A).map
        (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd)).flatten:=by
    induction owners with
    | nil=>rfl
    | cons a rest ih=>simp [ih]
  rw [hFlat,actualOwnerBankFlattenJan02]
  change _=actualFullBankOrderedProd odd (owners.map (fun A I=>
    actualIntrinsicOwnerOriginalDivisorJan02 Γ F mult A •
      actualFullBankOrderedProd odd
        ((actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult A).map
          (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd)) I)) I
  rw [actualOwnerBankListScaleJan02]
  have hd:(owners.map (actualIntrinsicOwnerOriginalDivisorJan02 Γ F mult)).prod=
      ∏r:Reg,((mult r).factorial:ℂ)⁻¹:=by
    dsimp [owners]
    rw [Finset.prod_toList,actualIntrinsicOwnerDivisorProductJan02]
  simpa [hd,List.map_map,Function.comp_def]


end
end Step17Source.Occupied.Marked
