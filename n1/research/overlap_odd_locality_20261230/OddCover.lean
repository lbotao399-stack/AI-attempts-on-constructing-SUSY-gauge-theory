import OddSplit
import OddFaces

/-!
# Localizing the right-hand test over a compact spacelike set
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set Filter Topology

def BoxOK (P : Test → Test → Prop) (U V : Set E4) : Prop :=
  ∀ f g : Test, HasCompactSupport f → HasCompactSupport g →
    tsupport f ⊆ U → tsupport g ⊆ V → P f g

theorem tube (x y : E4) (h : (x 0 - y 0)^2 < spaceSq (x-y)) :
    ∃ U V : Set E4, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∃ u, Direction u ∧ ∀ p ∈ U, ∀ q ∈ V, Cone u (p-q) := by
  obtain ⟨u,d,c⟩ := some_cone h
  have o : IsOpen {z : E4 × E4 | Cone u (z.1-z.2)} :=
    (cone_open u).preimage (continuous_fst.sub continuous_snd)
  obtain ⟨U,V,a,b,r,l,s⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_singleton (x := y)) o (by simpa using c)
  exact ⟨_,_,a,b,r rfl,l rfl,u,d,fun p hp q hq => s (show (p,q) ∈ U ×ˢ V from ⟨hp,hq⟩)⟩

theorem right_cover (P : Test → Test → Prop) (p0 : ∀ f, P f 0)
    (plus : ∀ f g k, P f g → P f k → P f (g+k))
    (base : ∀ f g : Test, HasCompactSupport f → HasCompactSupport g →
      ∀ u, Direction u → Faces u f g → P f g)
    {K : Set E4} (c : IsCompact K) (x : E4)
    (h : ∀ y ∈ K, (x 0 - y 0)^2 < spaceSq (x-y)) :
    ∃ U V : Set E4, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ BoxOK P U V := by
  refine c.induction_on (p := fun K => ∃ U V : Set E4, IsOpen U ∧ IsOpen V ∧
    x ∈ U ∧ K ⊆ V ∧ BoxOK P U V) ?_ ?_ ?_ ?_
  · refine ⟨univ,∅,isOpen_univ,isOpen_empty,mem_univ _,subset_rfl,?_⟩
    intro f g _ _ _ z
    have e := tsupport_eq_empty_iff.mp (eq_empty_of_subset_empty z)
    have E : g = 0 := by ext y; exact congrFun e y
    rw [E]
    exact p0 _
  · rintro _ _ i ⟨U,V,a,b,e,j,l⟩
    exact ⟨U,V,a,b,e,i.trans j,l⟩
  · rintro _ _ ⟨U,V,a,b,e,j,l⟩ ⟨U',V',a',b',e',j',l'⟩
    refine ⟨U ∩ U',V ∪ V',a.inter a',b.union b',⟨e,e'⟩,union_subset_union j j',?_⟩
    intro f g cf cg k m
    obtain ⟨g₁,g₂,rfl,c₁,c₂,i₁,i₂⟩ := open_split g cg V V' b b' m
    exact plus _ _ _ (l f g₁ cf c₁ (k.trans inter_subset_left) i₁)
      (l' f g₂ cf c₂ (k.trans inter_subset_right) i₂)
  · intro y hy
    obtain ⟨U,V,a,b,e,j,u,d,i⟩ := tube x y (h y hy)
    refine ⟨V,mem_nhdsWithin_of_mem_nhds (b.mem_nhds j),U,V,a,b,e,subset_rfl,?_⟩
    intro f g cf cg l m
    exact base _ _ cf cg u d fun p hp q hq => i p (l hp) q (m hq)

#print axioms OddLocal.BoxOK
#print axioms OddLocal.tube
#print axioms OddLocal.right_cover
end OddLocal
