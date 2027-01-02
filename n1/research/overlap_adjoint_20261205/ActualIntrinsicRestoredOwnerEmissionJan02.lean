import ActualIntrinsicEmittedBadSupportJan02
import OriginalActualFlaggedCorrectionOwner851
import ActualIntrinsicEmittedGeometryJan02

/-! Original restored owner, not whole packing. The owner graph and
numbered occurrence type are computed using OLD support. Only after
this quotient do we union the outgoing test supports. In particular
two distinct old owners are not merged even if their new output tests
intersect. Original correction copies remain numbered; no new
factorial or mark group is introduced. Source candidate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {Site Label Mark Out:Type*}
 [DecidableEq Site][Fintype Label][DecidableEq Label]
 [Fintype Mark][LinearOrder Mark][Fintype Out][LinearOrder Out]
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=Mark)(Out:=Out)
variable (Γ:Label→Activity)(test:Label→Finset Site)(F:Finset Label){H:ℕ}
local notation "Flag"=>ActualSelectedFlaggedFull Γ F
local notation "Reg"=>actualFullOmittedRegular Γ F (H:=H)
local notation "B"=>fun (f:Flag)=>(Γ f.val).X
local notation "C"=>fun (r:Reg)=>actualFullRegularRootedSupport Γ r.val
local notation "J"=>fun (f:Flag)=>(Γ f.val).D
variable (mult:Reg→ℕ)
local notation "Occ"=>Occurrence B C mult
local notation "Owner"=>RestoredOwner B C mult

def actualIntrinsicOwnerEmittedOccurrenceSupportJan02(o:Occ):Finset Site:=
  match o with
  | .inl f=>actualEmittedLeafSupportJan02 Γ test f.val
  | .inr r=>actualEmittedRegularSupportJan02 Γ test r.1.val

theorem actualIntrinsicOwnerEmittedOccurrenceOldSubsetJan02(o:Occ):
    occurrenceSupport B C mult o⊆
      actualIntrinsicOwnerEmittedOccurrenceSupportJan02 Γ test F mult o:=by
  cases o with
  | inl f=>exact Finset.subset_union_left
  | inr r=>exact actualEmittedRegularSupportOldSubsetJan02 Γ test r.1.val

def actualIntrinsicOwnerEmittedSupportJan02(A:Owner):Finset Site:=by
  classical
  exact Finset.univ.filter fun x=>∃o:Occ,restoredOwner B C mult o=A∧
    x∈actualIntrinsicOwnerEmittedOccurrenceSupportJan02 Γ test F mult o

def actualIntrinsicOwnerEmittedFlagsJan02(A:Owner):Finset Site:=by
  classical
  exact Finset.univ.filter fun x=>x∈assignedRestoredFlags B C mult J A

theorem actualIntrinsicOwnerEmittedOldSubsetJan02(A:Owner)(x:Site)
    (hx:x∈restoredSupport B C mult A):
    x∈actualIntrinsicOwnerEmittedSupportJan02 Γ test F mult A:=by
  classical
  obtain ⟨o,ho,hx⟩:=hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,o,ho,
    actualIntrinsicOwnerEmittedOccurrenceOldSubsetJan02 Γ test F mult o hx⟩

theorem actualIntrinsicOwnerEmittedFlagsSubsetJan02(A:Owner)
    (hsub:∀l,(Γ l).D⊆(Γ l).X):
    actualIntrinsicOwnerEmittedFlagsJan02 Γ F mult A⊆
      actualIntrinsicOwnerEmittedSupportJan02 Γ test F mult A:=by
  classical
  intro x hx
  obtain ⟨f,hf,hx⟩:=(Finset.mem_filter.mp hx).2
  apply actualIntrinsicOwnerEmittedOldSubsetJan02 Γ test F mult A
  exact ⟨.inl f,hf,hsub f.val hx⟩

/-- Restrict the genuinely numbered original flag/correction list to
one old owner. The chosen list is a restriction of the original full
packing order; repeated corrections are retained as occurrences. -/
def actualIntrinsicOwnerOldOccurrenceListJan02(A:Owner):List Occ:=by
  classical
  exact (((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.attach).map
      (fun f=>Sum.inl ⟨f.val,Finset.mem_toList.mp f.property⟩) ++
    (List.ofFn fun i:Fin (Fintype.card Reg)=>
      let r:Reg:=(Fintype.equivFin Reg).symm i
      List.ofFn fun j:Fin (omittedMultiplicity B C mult r)=>
        (Sum.inr ⟨r,j⟩:Occ)).flatten).filter
          (fun o=>decide (restoredOwner B C mult o=A))

/-- Every member of the literal omitted tuple subtype already
hits a flagged support. Hence its numbered original occurrence count
is exactly its original multiplicity, without a second exclusion. -/
theorem actualIntrinsicOmittedMultiplicityJan02(r:Reg):
    omittedMultiplicity B C mult r=mult r:=by
  classical
  have hr:∃f:Flag,¬Disjoint (B f) (C r):=by
    simpa [actualFullOmittedRegular,excludedLabels] using r.property
  simp [omittedMultiplicity,hr]

/-- Original multiplicity belongs to exactly one old owner, including
all repeated copies. The following finite index is obtained AFTER
the original overlap graph, not by the enlarged emission support. -/
def actualIntrinsicOwnerOmittedRosterJan02(A:Owner):Finset Reg:=by
  classical
  exact Finset.univ.filter fun r=>∃i:Fin (omittedMultiplicity B C mult r),
    restoredOwner B C mult (.inr ⟨r,i⟩)=A

def actualIntrinsicOwnerOriginalDivisorJan02(A:Owner):ℂ:=
  ∏r∈actualIntrinsicOwnerOmittedRosterJan02 Γ F mult A,
    ((mult r).factorial:ℂ)⁻¹

theorem actualIntrinsicOwnerOmittedUniqueJan02(A A':Owner)(r:Reg)
    (ha:r∈actualIntrinsicOwnerOmittedRosterJan02 Γ F mult A)
    (ha':r∈actualIntrinsicOwnerOmittedRosterJan02 Γ F mult A'):
    A=A':=by
  classical
  obtain ⟨i,hi⟩:=(Finset.mem_filter.mp ha).2
  obtain ⟨j,hj⟩:=(Finset.mem_filter.mp ha').2
  exact hi.symm.trans ((actualRepeatedCorrectionOneOwner B C mult
    ⟨r,i⟩ ⟨r,j⟩ rfl).trans hj)

/-- A bank is precisely the original flag bank or the original
negative connected correction copy, not a second integral. -/
def actualIntrinsicOwnerOccurrenceBankJan02(odd:Mark→Bool)(o:Occ):Bank:=
  match o with
  | .inl f=>(Γ f.val).bank
  | .inr r=>actualFullCorrectionCopy Γ F odd r.1

theorem actualIntrinsicOwnerOccurrenceListCompleteJan02(A:Owner)(o:Occ):
    o∈actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult A↔
      restoredOwner B C mult o=A:=by
  classical
  unfold actualIntrinsicOwnerOldOccurrenceListJan02
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · exact And.right
  · intro ha
    refine ⟨?_,ha⟩
    cases o with
    | inl f=>exact List.mem_append_left _
        (List.mem_map.mpr ⟨⟨f.val,Finset.mem_toList.mpr f.property⟩,by simp,rfl⟩)
    | inr r=>
      apply List.mem_append_right
      apply List.mem_flatten.mpr
      refine ⟨List.ofFn (fun j:Fin (omittedMultiplicity B C mult r.1)=>
        (Sum.inr ⟨r.1,j⟩:Occ)),?_,?_⟩
      · exact List.mem_ofFn.mpr ⟨(Fintype.equivFin Reg) r.1,by simp⟩
      · exact List.mem_ofFn.mpr ⟨r.2,by cases r; rfl⟩

variable (Bad:Finset Site)
variable (hZero:∀l,Bad∩actualEmittedLeafSupportJan02 Γ test l≠(Γ l).D→(Γ l).value=0)

/-- A failed test in any actual numbered constituent annihilates the
same owner-local product. Even when the old owner support is good,
an outgoing test outside it must be respected. -/
theorem actualIntrinsicOwnerOccurrenceBankMaskZeroJan02(odd:Mark→Bool)(o:Occ)
    (h:Bad∩actualIntrinsicOwnerEmittedOccurrenceSupportJan02 Γ test F mult o≠
      (match o with | .inl f=>(Γ f.val).D | .inr _=>∅)):
    actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd o=(fun _=>0):=by
  cases o with
  | inl f=>
    have hz:=hZero f.val h
    funext I
    simp [actualIntrinsicOwnerOccurrenceBankJan02,ActualIntegratedFullActivity.bank,hz]
  | inr r=>
    have hz:=actualEmittedRegularMaskZeroJan02 Γ test Bad hZero odd r.1.val h
    funext I
    simp [actualIntrinsicOwnerOccurrenceBankJan02,actualFullCorrectionCopy,hz]

/-- The union of the exact outgoing tests has precisely the original
assigned flags whenever every original numbered bank survives. -/
theorem actualIntrinsicOwnerEmittedMaskZeroJan02(A:Owner)(odd:Mark→Bool)
    (h:Bad∩actualIntrinsicOwnerEmittedSupportJan02 Γ test F mult A≠
      actualIntrinsicOwnerEmittedFlagsJan02 Γ F mult A):
    actualFullBankOrderedProd odd
      ((actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult A).map
        (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd))=(fun _=>0):=by
  classical
  by_contra hn
  have he:∀o:Occ,restoredOwner B C mult o=A→
      Bad∩actualIntrinsicOwnerEmittedOccurrenceSupportJan02 Γ test F mult o=
        (match o with | .inl f=>(Γ f.val).D | .inr _=>∅):=by
    intro o ho
    by_contra hf
    apply hn
    apply actualFullBankOrderedProdZeroJan02
    exact List.mem_map.mpr ⟨o,
      (actualIntrinsicOwnerOccurrenceListCompleteJan02 Γ F mult A o).mpr ho,
      actualIntrinsicOwnerOccurrenceBankMaskZeroJan02 Γ test F mult Bad hZero odd o hf⟩
  apply h
  ext x
  constructor
  · intro hx
    obtain ⟨hb,hy⟩:=Finset.mem_inter.mp hx
    obtain ⟨o,ho,hx⟩:=(Finset.mem_filter.mp hy).2
    have hi:=Finset.mem_inter.mpr ⟨hb,hx⟩
    rw [he o ho] at hi
    cases o with
    | inl f=>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,ho,hi⟩
    | inr r=>exact False.elim (Finset.notMem_empty _ hi)
  · intro hx
    obtain ⟨f,hf,hx⟩:=(Finset.mem_filter.mp hx).2
    have hi:=Finset.mem_inter.mp ((he (.inl f) hf).symm ▸ hx)
    exact Finset.mem_inter.mpr ⟨hi.1,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,.inl f,hf,hi.2⟩⟩

/-- Actual signed owner contribution, with the original correction
factorial and literal original relative order. Overall owner regrouping
uses the original total-even bank permutation theorem; no change to
this old owner is induced by its new outgoing support. -/
def actualIntrinsicOwnerEmittedBankJan02(A:Owner)(odd:Mark→Bool):Bank:=
  fun I=>actualIntrinsicOwnerOriginalDivisorJan02 Γ F mult A •
    actualFullBankOrderedProd odd
      ((actualIntrinsicOwnerOldOccurrenceListJan02 Γ F mult A).map
        (actualIntrinsicOwnerOccurrenceBankJan02 Γ F mult odd)) I

theorem actualIntrinsicOwnerEmittedBankMaskZeroJan02(A:Owner)(odd:Mark→Bool)
    (h:Bad∩actualIntrinsicOwnerEmittedSupportJan02 Γ test F mult A≠
      actualIntrinsicOwnerEmittedFlagsJan02 Γ F mult A):
    actualIntrinsicOwnerEmittedBankJan02 Γ F mult A odd=(fun _=>0):=by
  funext I
  simp [actualIntrinsicOwnerEmittedBankJan02,
    actualIntrinsicOwnerEmittedMaskZeroJan02 Γ test F mult Bad hZero A odd h]

end
end Step17Source.Occupied.Marked
