import ActualStrictCanonicalFiberOrderJan02
import Mathlib.Tactic

/-! Same local canonical two-list input ordering for two distinct
global completions. The original strict tagged sorted-filter
word is authoritative; no new numerical path sort or outside
ordinal is introduced. -/
namespace ActualExplicitCanonicalKeyFilterReplayJan02
variable {F:Type}[LinearOrder F]
open ActualStrictCanonicalFiberOrderJan02

theorem filteredWordEqFromMem(A C A' C':Finset F)(p p':Sum F F→Bool)
    (h:∀k,k∈(word A C).filter p↔k∈(word A' C').filter p'):
    (word A C).filter p=(word A' C').filter p':=by
  have ha:A.filter (fun x=>p (.inl x))=A'.filter (fun x=>p' (.inl x)):=by
    ext x
    simpa [word,List.mem_filter] using h (.inl x)
  have hc:C.filter (fun x=>p (.inr x))=C'.filter (fun x=>p' (.inr x)):=by
    ext x
    simpa [word,List.mem_filter] using h (.inr x)
  have hp:p=keepTag (fun x=>p (.inl x)) (fun x=>p (.inr x)):=by
    funext x; cases x <;> rfl
  have hp':p'=keepTag (fun x=>p' (.inl x)) (fun x=>p' (.inr x)):=by
    funext x; cases x <;> rfl
  nth_rw 1 [hp]
  nth_rw 1 [hp']
  rw [←wordFilter,←wordFilter,ha,hc]

/-- Strict physical order of the two tagged signed lists:
incoming precedes comparison, and each original signed
basis is sorted strictly within its own tag. -/
def before:Sum F F→Sum F F→Prop
  | .inl a,.inl b=>a<b
  | .inl _, .inr _=>True
  | .inr _, .inl _=>False
  | .inr a,.inr b=>a<b

theorem beforeAsymm(a b:Sum F F)(h:before a b):¬before b a:=by
  cases a <;> cases b <;> simp_all [before,not_lt_of_ge]

theorem strictBasisSort(A:Finset F):(A.sort (·≤·)).Pairwise (·<·):=by
  have hN: (A.sort (·≤·)).Pairwise (·≠·):=Finset.sort_nodup A _
  have hL:=Finset.pairwise_sort A (·≤·)
  have h:=List.pairwise_and_iff.mpr ⟨hL,hN⟩
  exact h.imp (fun _ _ ha=>lt_of_le_of_ne ha.1 ha.2)

theorem wordPairwise(A C:Finset F):(word A C).Pairwise before :=by
  unfold word
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · exact (strictBasisSort A).map _ (fun _ _ h=>h)
  · exact (strictBasisSort C).map _ (fun _ _ h=>h)
  · intro a ha c hc
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hc
    trivial

/-- Relative physical input order is independent of the rest
of the selected global bases. This is why a true local sender
and acceptor stay forward-ordered after assembly. -/
theorem wordOrderTransport(A C A' C':Finset F)
    (i j:Fin (word A C).length)(i' j':Fin (word A' C').length)
    (hi:(word A C).get i=(word A' C').get i')
    (hj:(word A C).get j=(word A' C').get j')
    (hlt:i<j):i'<j':=by
  have h:before ((word A C).get i) ((word A C).get j):=
    List.pairwise_iff_getElem.mp (wordPairwise A C) i.val j.val i.isLt j.isLt hlt
  rw [hi,hj] at h
  rcases lt_trichotomy i' j' with h₁|h₁|h₁
  · exact h₁
  · subst j'
    exact False.elim ((beforeAsymm _ _ h) h)
  · have h':before ((word A' C').get j') ((word A' C').get i'):=
      List.pairwise_iff_getElem.mp (wordPairwise A' C') j'.val i'.val j'.isLt i'.isLt h₁
    exact False.elim ((beforeAsymm _ _ h) h')

/-- Exact labelled list equality once original key order is
equal and the literal label at each shared key is unique. -/
theorem labelledListEq {A B:Type}(key:A→B)(xs ys:List A)
    (hmap:xs.map key=ys.map key)
    (hlabel:∀x∈xs,∀y∈ys,key x=key y→x=y):xs=ys:=by
  induction xs generalizing ys with
  | nil=>
    cases ys <;> simp_all
  | cons x xs ih=>
    cases ys with
    | nil=>simp at hmap
    | cons y ys=>
      have hh:=List.cons.inj hmap
      have he:=hlabel x (by simp) y (by simp) hh.1
      have ht:=ih ys hh.2 (fun a ha b hb hab=>hlabel a (by simp [ha]) b (by simp [hb]) hab)
      rw [he,ht]

end ActualExplicitCanonicalKeyFilterReplayJan02
