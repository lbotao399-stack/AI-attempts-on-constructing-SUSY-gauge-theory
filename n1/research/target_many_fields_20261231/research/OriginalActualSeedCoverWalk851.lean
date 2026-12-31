import OriginalActualGeneratedSeedGeometry851
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic

/-! Exact actual seed-component spanning-walk producer for (12.10).
Grow a closed walk by inserting the two oriented traversals of
one edge from its current physical support to a new vertex.
Every insertion acquires precisely one new typed seed. This
does not assume the injective walk roster of the counting bound. -/
namespace XuGap.ActualSeedCoverWalk851
open SimpleGraph
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]

omit [Fintype V] [DecidableEq V] in theorem exitWalk (G:SimpleGraph V) (S:Set V) {u v:V}
    (p:G.Walk u v)(hu:u∈S)(hv:v∉S):∃x∈S,∃y∉S,G.Adj x y:=by
  induction p with
  | nil=>exact (hv hu).elim
  | @cons a b c e p ih=>
    by_cases hb:b∈S
    · exact ih hb hv
    · exact ⟨a,hu,b,hb,e⟩

omit [Fintype V] in theorem insertNewWalk (G:SimpleGraph V)(root x y:V)
    (p:G.Walk root root)(hx:x∈p.support)(_hy:y∉p.support)(hxy:G.Adj x y):
    ∃q:G.Walk root root,q.length=p.length+2∧q.support.toFinset=insert y p.support.toFinset:=by
  obtain ⟨a,b,he⟩:=SimpleGraph.Walk.mem_support_iff_exists_append.mp hx
  let loop:G.Walk x x:=.cons hxy (.cons hxy.symm .nil)
  refine ⟨a.append (loop.append b),?_,?_⟩
  · rw [he]
    simp [loop,SimpleGraph.Walk.length_append]
    omega
  · ext z
    simp only [List.mem_toFinset,Finset.mem_insert,SimpleGraph.Walk.mem_support_append_iff]
    rw [he,SimpleGraph.Walk.mem_support_append_iff]
    simp [loop,SimpleGraph.Walk.support]
    by_cases hz:z=x
    · subst z
      simp [a.end_mem_support]
    · simp [hz];tauto

theorem extendCoverWalk (G:SimpleGraph V)(hG:G.Connected)(root:V)
    (p:G.Walk root root)(hLen:p.length+2=2*p.support.toFinset.card):
    ∃q:G.Walk root root,q.support.toFinset=Finset.univ∧q.length+2=2*Fintype.card V:=by
  classical
  let m:=Fintype.card V-p.support.toFinset.card
  have hm:m=Fintype.card V-p.support.toFinset.card:=rfl
  clear_value m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih=>
    by_cases hfull:p.support.toFinset=Finset.univ
    · refine ⟨p,hfull,?_⟩
      rw [hfull,Finset.card_univ] at hLen
      exact hLen
    · have hproper:p.support.toFinset ⊂ (Finset.univ:Finset V):=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hfull⟩
      obtain ⟨y,_,hy⟩:=Finset.exists_of_ssubset hproper
      obtain ⟨w⟩:=hG root y
      have hroot:root∈(p.support.toFinset:Set V):=by simp
      have hyn:y∉(p.support.toFinset:Set V):=hy
      obtain ⟨a,ha,b,hb,hab⟩:=exitWalk G (p.support.toFinset:Set V) w hroot hyn
      have ha':a∈p.support:=by simpa using ha
      have hb':b∉p.support:=by simpa using hb
      obtain ⟨p',h1,h2⟩:=insertNewWalk G root a b p ha' hb' hab
      have hcard:p'.support.toFinset.card=p.support.toFinset.card+1:=by
        rw [h2,Finset.card_insert_of_notMem hb]
      have hlt:p.support.toFinset.card<Fintype.card V:=by
        simpa using Finset.card_lt_card hproper
      have hlt':Fintype.card V-p'.support.toFinset.card<m:=by rw [hcard,hm];omega
      exact ih _ hlt' p' (by rw [h1,hcard];omega) rfl

theorem actualConnectedCoverWalk (G:SimpleGraph V)(hG:G.Connected)(root:V):
    ∃p:G.Walk root root,p.support.toFinset=Finset.univ∧p.length+2=2*Fintype.card V:=
  extendCoverWalk G hG root .nil (by simp)

variable {X Seed:Type}[Fintype X][Fintype Seed][PseudoMetricSpace X]

open NativeSchwartz

theorem actualNativeOwnerCoverWalk (sites:Seed→Finset X)(r:ℝ)
    (A:originalFullSeedComponent851 sites r)(root:A):
    letI:=Fintype.ofFinite A
    letI:=Classical.decEq A
    ∃p:A.toSimpleGraph.Walk root root,p.support.toFinset=Finset.univ∧p.length+2=2*Fintype.card A:=by
  classical
  letI:=Fintype.ofFinite A
  letI:=Classical.decEq A
  exact @actualConnectedCoverWalk A (Fintype.ofFinite A) (Classical.decEq A) A.toSimpleGraph A.connected_toSimpleGraph root

end
end XuGap.ActualSeedCoverWalk851
#print axioms XuGap.ActualSeedCoverWalk851.insertNewWalk
#print axioms XuGap.ActualSeedCoverWalk851.actualConnectedCoverWalk
#print axioms XuGap.ActualSeedCoverWalk851.actualNativeOwnerCoverWalk
