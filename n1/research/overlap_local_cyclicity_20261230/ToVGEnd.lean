import ToVGFirst
import ToVGShift

/-! The tail is a shorter positive word after moving backwards by a strict gap. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open GoT OsReflection
namespace GapWords

theorem peel : PeelClaim := by
  intro L R M C U s erase k b j
  by_cases e : b.val = []
  · exact Or.inl (Subtype.ext e)
  right
  obtain ⟨p,q,a,t,l⟩ := first b.val e (fun _ i => (j.1 _ i).2) j.2
  have r : (p ++ q).Sublist b.val := by
    rw [t]
    exact (List.append_sublist_append_left _).mpr (List.Sublist.cons a (List.Sublist.refl _))
  have z : a ∈ b.val := by rw [t]; simp
  have d : Continuous (fun x : E4 => x 0) := by fun_prop
  obtain ⟨x,hx,m⟩ := (b.property.2 a z).1.exists_isMaxOn (j.1 _ z).2 d.continuousOn
  obtain ⟨τ,n,o⟩ := gap (R := R) (p ++ q) (x 0) fun y hy =>
    ⟨(j.1 _ (r.subset hy)).2,(b.property.2 y (r.subset hy)).1,l y hy x hx⟩
  have ht := (b.property.2 a z).2 x hx |>.trans n
  have u : Right R (p ++ q) := by
    refine ⟨erase p q a ?_,fun c hc => b.property.2 c (r.subset hc)⟩
    rw [← t]
    exact b.property.1
  let w : Word R := ⟨p ++ q,u⟩
  have wj : separated R U w := ⟨fun c hc => j.1 c (r.subset hc),j.2.sublist r⟩
  obtain ⟨v,g,h,c⟩ := retreat M C U s k w wj ⟨τ,ht.le⟩ o
  refine ⟨p,q,a,⟨τ,ht.le⟩,v,t,(j.1 _ z).1,ht,fun y hy => (m hy).trans_lt n,g,h,?_⟩
  rw [c,t]
  change (p ++ q).length < _
  simp

#print axioms GapWords.peel
end GapWords
