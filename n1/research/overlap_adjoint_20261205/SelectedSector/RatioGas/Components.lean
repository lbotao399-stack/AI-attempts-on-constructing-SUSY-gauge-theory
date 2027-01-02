import RatioGas.Cover

/-! Equivalence with the project overlap graph on the chosen labels. A single site forces all nonempty attached selections to be connected. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open scoped Classical
variable {I T : Type} [DecidableEq T] (A : I → Finset T) (S : Finset T) (z : T)
    {u v K : Finset I} {i : I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [DecidableEq I]
variable {a R : ℝ} (ha : 0 ≤ a)
  (site : ∀ z (K : Finset I), (∀ i ∈ K, z ∈ A i) →
    ∑ i ∈ K, p i * Real.exp (a*(A i).card) ≤ R)
  (small : 1+R ≤ Real.exp a)

open PhysicalKeys

omit [DecidableEq T] [DecidableEq I] in
theorem components :
    attached A S v ↔ ∀ i : v, ∃ j : v,
      component (A ∘ Subtype.val : v → Finset T) i = component (A ∘ Subtype.val) j ∧
        ¬Disjoint (A j) S := by
  constructor
  · intro h i
    let P := fun x => ∀ hx : x ∈ v, ∃ j : v,
      component (A ∘ Subtype.val) (⟨x,hx⟩ : v) = component (A ∘ Subtype.val) j ∧
        ¬Disjoint (A j) S
    refine h P (fun x hx h _ => ⟨⟨x,hx⟩,rfl,h⟩) ?_ i i.property i.property
    intro x hx y hy d px e
    obtain ⟨j,g,s⟩ := px hx
    exact ⟨j,(Quot.sound (r:=touch (A ∘ Subtype.val : v → Finset T))
      (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) d).symm.trans g,s⟩
  intro h P start step x hx
  obtain ⟨j,g,c⟩ := h ⟨x,hx⟩
  have move (i j : v) (e : Relation.EqvGen (touch (A ∘ Subtype.val : v → Finset T)) i j) :
      P i ↔ P j := by
    induction e with
    | rel i j d => exact ⟨step _ i.property _ j.property d,step _ j.property _ i.property fun k => d k.symm⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  exact (move _ _ ((same_component _ _ _).mp g)).mpr (start j j.property c)

omit [DecidableEq T] [DecidableEq I] in
theorem connected :
    v.Nonempty ∧ attached A {z} v ↔
      (∃ i ∈ v, z ∈ A i) ∧ ∀ i j : v,
        component (A ∘ Subtype.val) i = component (A ∘ Subtype.val) j := by
  rw [components]
  constructor
  · rintro ⟨⟨i,hi⟩,w⟩
    obtain ⟨j,_,t⟩ := w ⟨i,hi⟩
    refine ⟨⟨j,j.property,by simpa using t⟩,?_⟩
    intro a b
    obtain ⟨c,hc,u⟩ := w a
    obtain ⟨d,hd,v'⟩ := w b
    have p : touch (A ∘ Subtype.val : v → Finset T) c d :=
      Finset.not_disjoint_iff.mpr ⟨z,by simpa using u,by simpa using v'⟩
    exact hc.trans ((Quot.sound p).trans hd.symm)
  rintro ⟨⟨i,hi,hz⟩,k⟩
  exact ⟨⟨i,hi⟩,fun a => ⟨⟨i,hi⟩,k _ _,by simpa using hz⟩⟩

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.components
#print axioms XuGap.RatioGas.connected
