import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! Literal insertion/sort recurrence of the original
ActualCanonicalOpenWord851, independently strict checked.
The coefficient of every collision-free canonical word is
the exact inversion sign, not an assumed commuting exterior
coefficient. -/
namespace ActualExplicitCanonicalInversionJan02
variable {S:Type*}[LinearOrder S]
def insertOpen (i:S):List S→Option (ℂ×List S)
  | []=>some (1,[i])
  | j::rest=>if i=j then none else
      if i < j then some (1,i::j::rest) else
        (insertOpen i rest).map (fun t=>(-t.1,j::t.2))
def actualCanonicalOpen : List S→Option (ℂ×List S)
  | []=>some (1,[])
  | i::rest=>(actualCanonicalOpen rest).bind (fun t=>
      (insertOpen i t.2).map (fun q=>(t.1*q.1,q.2)))

def lowerCount (i:S)(w:List S):ℕ:=w.countP (fun j=>decide (j < i))
def invCount : List S→ℕ
  | []=>0
  | i::w=>lowerCount i w+invCount w

theorem lowerCount_zero {i:S}{w:List S}(h:∀ j ∈ w, ¬ j < i):lowerCount i w=0:=by
  induction w with
  | nil=>rfl
  | cons j w ih=>
    simp [lowerCount,List.countP_cons,h j (by simp),show w.countP (fun j=>decide (j < i))=0 from
      ih (fun k hk=>h k (by simp [hk]))]

theorem lowerCount_perm (i:S){w v:List S}(h:w.Perm v):
    lowerCount i w=lowerCount i v:=by
  exact h.countP_eq (fun j => decide (j < i))

theorem insertData (i:S)(w:List S)(s:ℂ)(v:List S)
    (hs:w.Pairwise (· < ·))(h:insertOpen i w=some (s,v)):
    s=(-1:ℂ)^lowerCount i w ∧ v.Perm (i::w) ∧ v.Pairwise (· < ·):=by
  induction w generalizing s v with
  | nil=>
    simp [insertOpen] at h
    obtain ⟨rfl,rfl⟩:=h
    simp [lowerCount]
  | cons j w ih=>
    have ht:=List.pairwise_cons.mp hs
    by_cases he:i=j
    · simp [insertOpen,he] at h
    · by_cases hl:i < j
      · simp [insertOpen,he,hl] at h
        obtain ⟨rfl,rfl⟩:=h
        have hz:lowerCount i (j::w)=0:=by
          apply lowerCount_zero
          intro k hk
          rcases List.mem_cons.mp hk with rfl|hk
          · exact not_lt_of_ge hl.le
          · exact not_lt_of_ge (hl.trans (ht.1 k hk)).le
        refine ⟨by simp [hz],List.Perm.refl _,List.pairwise_cons.mpr ⟨?_,hs⟩⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact hl
        · exact hl.trans (ht.1 k hk)
      · rw [insertOpen,if_neg he,if_neg hl] at h
        cases hd:insertOpen i w with
        | none=>simp [hd] at h
        | some t=>
          rcases t with ⟨a,q⟩
          simp [hd] at h
          obtain ⟨rfl,rfl⟩:=h
          obtain ⟨hsign,hperm,hsorted⟩:=ih _ _ ht.2 hd
          have hj:j < i:=lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm he)
          refine ⟨?_,(hperm.cons j).trans (List.Perm.swap i j w),List.pairwise_cons.mpr ⟨?_,hsorted⟩⟩
          · rw [hsign]
            simp [lowerCount,List.countP_cons,hj,pow_add]
          · intro k hk
            have hmem:=hperm.mem_iff.mp hk
            rcases List.mem_cons.mp hmem with rfl|hkw
            · exact hj
            · exact ht.1 k hkw

theorem canonicalData (w:List S)(s:ℂ)(v:List S)
    (h:actualCanonicalOpen w=some (s,v)):
    s=(-1:ℂ)^invCount w ∧ v.Perm w ∧ v.Pairwise (· < ·):=by
  induction w generalizing s v with
  | nil=>
    simp [actualCanonicalOpen] at h
    obtain ⟨rfl,rfl⟩:=h
    simp [invCount]
  | cons i w ih=>
    rw [actualCanonicalOpen] at h
    cases he:actualCanonicalOpen w with
    | none=>simp [he] at h
    | some t=>
      rcases t with ⟨a,u⟩
      obtain ⟨ha,hperm,hsorted⟩:=ih _ _ he
      cases hd:insertOpen i u with
      | none=>simp [he,hd] at h
      | some q=>
        rcases q with ⟨b,v'⟩
        simp [he,hd] at h
        obtain ⟨rfl,rfl⟩:=h
        obtain ⟨hb,hp,hs⟩:=insertData i u b v' hsorted hd
        refine ⟨?_,hp.trans (hperm.cons i),hs⟩
        rw [ha,hb,lowerCount_perm i hperm,invCount,pow_add,mul_comm]

theorem insertExists (i:S)(w:List S)(h:i∉w):∃t,insertOpen i w=some t:=by
  induction w with
  | nil=>exact ⟨_,rfl⟩
  | cons j w ih=>
    have he:i≠j:=fun hEq=>h (by simp [hEq])
    by_cases hl:i < j
    · exact ⟨(1,i::j::w),by simp [insertOpen,he,hl]⟩
    · obtain ⟨t,ht⟩:=ih (fun hp=>h (by simp [hp]))
      exact ⟨(-t.1,j::t.2),by simp [insertOpen,he,hl,ht]⟩

theorem canonicalExists (w:List S)(h:w.Nodup):
    ∃s v,actualCanonicalOpen w=some (s,v):=by
  induction w with
  | nil=>exact ⟨1,[],rfl⟩
  | cons i w ih=>
    obtain ⟨a,u,hu⟩:=ih (List.nodup_cons.mp h).2
    have hperm:=(canonicalData w a u hu).2.1
    have hi:i∉u:=fun hi=>(List.nodup_cons.mp h).1 (hperm.mem_iff.mp hi)
    obtain ⟨⟨b,v⟩,hv⟩:=insertExists i u hi
    exact ⟨a*b,v,by simp [actualCanonicalOpen,hu,hv]⟩

theorem canonicalSignSquare (w:List S)(s:ℂ)(v:List S)
    (h:actualCanonicalOpen w=some (s,v)):s*s=1:=by
  rw [(canonicalData w s v h).1,←pow_add,←two_mul,pow_mul]
  norm_num

end ActualExplicitCanonicalInversionJan02
#print axioms ActualExplicitCanonicalInversionJan02.insertData
#print axioms ActualExplicitCanonicalInversionJan02.canonicalData
#print axioms ActualExplicitCanonicalInversionJan02.canonicalExists
#print axioms ActualExplicitCanonicalInversionJan02.canonicalSignSquare
