import OriginalActualWickOrderedRecords851
import Mathlib.Tactic

/-! Canonical actual ordered exterior output word. Distinct output
signed slots are sorted by their fixed order, with one fermionic sign;
a collision is literally zero by the native exterior square identity.
No collapsed coefficient or supplied arbitrary σ sign. -/
namespace XuGap.ActualCanonicalOpenWord851
open CliffordAlgebra ActualWickOrderedRecords851
noncomputable section
variable {S V:Type*}[LinearOrder S][AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)

def insertOpen (i:S):List S→Option (ℂ×List S)
  | []=>some (1,[i])
  | j::rest=>if i=j then none else
      if i<j then some (1,i::j::rest) else
        (insertOpen i rest).map (fun t=>(-t.1,j::t.2))

def actualCanonicalOpen : List S→Option (ℂ×List S)
  | []=>some (1,[])
  | i::rest=>(actualCanonicalOpen rest).bind (fun t=>
      (insertOpen i t.2).map (fun q=>(t.1*q.1,q.2)))

def evalOpen (u:S→V):Option (ℂ×List S)→CliffordAlgebra Q0
  | none=>0
  | some (s,w)=>s • openProduct u w

omit [LinearOrder S] in
theorem actualExteriorSwap (u:S→V)(i j:S):
    ι Q0 (u i)*ι Q0 (u j)= -(ι Q0 (u j)*ι Q0 (u i)):=by
  exact eq_neg_of_add_eq_zero_left (ι_mul_ι_add_swap_of_isOrtho (.all _ _))

theorem actualInsertOpenExact (u:S→V)(i:S)(w:List S):
    evalOpen u (insertOpen i w)=ι Q0 (u i)*openProduct u w:=by
  induction w with
  | nil=>simp [insertOpen,evalOpen,openProduct]
  | cons j w ih=>
    by_cases h:i=j
    · subst j
      simp only [insertOpen,evalOpen,openProduct,←mul_assoc]
      simp [ι_sq_scalar]
    · by_cases hlt:i<j
      · simp [insertOpen,h,hlt,evalOpen,openProduct]
      · rw [insertOpen,if_neg h,if_neg hlt]
        rw [openProduct,←mul_assoc,actualExteriorSwap u i j,neg_mul,mul_assoc,←ih]
        cases hz:insertOpen i w with
        | none=>simp [evalOpen]
        | some t=>
          rcases t with ⟨s,w'⟩
          simp [evalOpen,openProduct,neg_smul]

theorem actualCanonicalOpenExact (u:S→V)(w:List S):
    evalOpen u (actualCanonicalOpen w)=openProduct u w:=by
  induction w with
  | nil=>simp [actualCanonicalOpen,evalOpen,openProduct]
  | cons i w ih=>
    rw [actualCanonicalOpen,openProduct,←ih]
    cases hz:actualCanonicalOpen w with
    | none=>simp [evalOpen]
    | some t=>
      rcases t with ⟨s,w'⟩
      have hh:=actualInsertOpenExact u i w'
      cases hi:insertOpen i w' with
      | none=>
        have hzero:ι Q0 (u i)*openProduct u w'=0:=by simpa [hi,evalOpen] using hh.symm
        simp [hi,evalOpen,hzero]
      | some q=>
        rcases q with ⟨a,w''⟩
        have hword:a • openProduct u w''=ι Q0 (u i)*openProduct u w':=by simpa [hi,evalOpen] using hh
        simp [hi,evalOpen,←hword,smul_smul]

theorem actualInsertOpenData (i:S)(w:List S)(a:ℂ)(v:List S)
    (h:insertOpen i w=some (a,v)):‖a‖=1 ∧ v.Perm (i::w):=by
  induction w generalizing a v with
  | nil=>simp [insertOpen] at h; obtain ⟨rfl,rfl⟩:=h; simp
  | cons j w ih=>
    by_cases hj:i=j
    · simp [insertOpen,hj] at h
    · by_cases hlt:i<j
      · simp [insertOpen,hj,hlt] at h
        obtain ⟨rfl,rfl⟩:=h
        simp
      · rw [insertOpen,if_neg hj,if_neg hlt] at h
        cases hz:insertOpen i w with
        | none=>simp [hz] at h
        | some t=>
          rcases t with ⟨b,q⟩
          simp [hz] at h
          obtain ⟨rfl,rfl⟩:=h
          obtain ⟨hb,hperm⟩:=ih _ _ hz
          exact ⟨by simpa using hb, (hperm.cons j).trans (List.Perm.swap i j w)⟩

theorem actualInsertOpenSorted (i:S)(w:List S)(a:ℂ)(v:List S)
    (hs:w.Pairwise (·<·))(h:insertOpen i w=some (a,v)):v.Pairwise (·<·):=by
  induction w generalizing a v with
  | nil=>simp [insertOpen] at h; obtain ⟨_,rfl⟩:=h; simp
  | cons j w ih=>
    have hs':=List.pairwise_cons.mp hs
    by_cases hj:i=j
    · simp [insertOpen,hj] at h
    · by_cases hlt:i<j
      · simp [insertOpen,hj,hlt] at h
        obtain ⟨_,rfl⟩:=h
        exact List.pairwise_cons.mpr ⟨fun x hx=>by
          rcases List.mem_cons.mp hx with rfl|hh
          · exact hlt
          · exact hlt.trans (hs'.1 x hh),hs⟩
      · rw [insertOpen,if_neg hj,if_neg hlt] at h
        cases hz:insertOpen i w with
        | none=>simp [hz] at h
        | some t=>
          rcases t with ⟨b,q⟩
          simp [hz] at h
          obtain ⟨_,rfl⟩:=h
          have hperm:=(actualInsertOpenData i w b q hz).2
          exact List.pairwise_cons.mpr ⟨fun x hx=>by
            rcases List.mem_cons.mp (hperm.mem_iff.mp hx) with he|he
            · rw [he]; exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hj)
            · exact hs'.1 x he, ih b q hs'.2 hz⟩

theorem actualCanonicalOpenData (w:List S)(a:ℂ)(v:List S)
    (h:actualCanonicalOpen w=some (a,v)):‖a‖=1 ∧ v.Perm w ∧ v.Pairwise (·<·):=by
  induction w generalizing a v with
  | nil=>simp [actualCanonicalOpen] at h; obtain ⟨rfl,rfl⟩:=h; simp
  | cons i w ih=>
    rw [actualCanonicalOpen] at h
    cases hz:actualCanonicalOpen w with
    | none=>simp [hz] at h
    | some t=>
      rcases t with ⟨s,w'⟩
      obtain ⟨hs,hperm,hsort⟩:=ih _ _ hz
      cases hi:insertOpen i w' with
      | none=>simp [hz,hi] at h
      | some q=>
        rcases q with ⟨b,v'⟩
        simp [hz,hi] at h
        obtain ⟨rfl,rfl⟩:=h
        obtain ⟨hb,hp⟩:=actualInsertOpenData i w' b v' hi
        exact ⟨by simp [hs,hb],hp.trans (hperm.cons i),actualInsertOpenSorted i w' b v' hsort hi⟩

end
end XuGap.ActualCanonicalOpenWord851
#print axioms XuGap.ActualCanonicalOpenWord851.actualExteriorSwap
#print axioms XuGap.ActualCanonicalOpenWord851.actualInsertOpenExact
#print axioms XuGap.ActualCanonicalOpenWord851.actualCanonicalOpenExact
#print axioms XuGap.ActualCanonicalOpenWord851.actualInsertOpenData
#print axioms XuGap.ActualCanonicalOpenWord851.actualInsertOpenSorted
#print axioms XuGap.ActualCanonicalOpenWord851.actualCanonicalOpenData
