import PhysicalKeys.Intersection

/-! Use the actual positions of the word. Each connected component has to meet the specified set of sites. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)

def anchored (w : Fin n → I) : Prop :=
  ∀ i, ∃ j, component (A ∘ w) i = component (A ∘ w) j ∧ ¬Disjoint (A (w j)) S

def connected (w : Fin n → I) : Prop :=
  (∃ i, s ∈ A (w i)) ∧ (∀ i j, component (A ∘ w) i = component (A ∘ w) j)

omit [DecidableEq T] in
theorem spread (w : Fin n → I) (h : anchored A S w) (P : Fin n → Prop)
    (start : ∀ j, ¬Disjoint (A (w j)) S → P j)
    (step : ∀ i j, ¬Disjoint (A (w i)) (A (w j)) → P i → P j) (i : Fin n) : P i := by
  obtain ⟨j,e,t⟩ := h i
  have r : ∀ u v, Relation.EqvGen (touch (A ∘ w)) u v → (P u ↔ P v) := by
    intro u v p
    induction p with
    | rel u v g => exact ⟨step u v g,step v u fun d => g d.symm⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact (r i j ((same_component _ _ _).mp e)).mpr (start j t)

omit [DecidableEq T] in
theorem anchored_iff (w : Fin n → I) :
    anchored A S w ↔ ∀ P : Fin n → Prop,
      (∀ j, ¬Disjoint (A (w j)) S → P j) →
      (∀ i j, ¬Disjoint (A (w i)) (A (w j)) → P i → P j) → ∀ i, P i := by
  refine ⟨spread A S w,fun h => ?_⟩
  apply h (fun i => ∃ j, component (A ∘ w) i = component (A ∘ w) j ∧ ¬Disjoint (A (w j)) S)
  · exact fun i h => ⟨i,rfl,h⟩
  · rintro i j c ⟨k,e,g⟩
    exact ⟨k,(Quot.sound (r := touch (A ∘ w)) c).symm.trans e,g⟩

omit [DecidableEq T] in
theorem single (w : Fin (n+1) → I) : anchored A {s} w ↔ connected A s w := by
  have hits (i) : ¬Disjoint (A (w i)) {s} ↔ s ∈ A (w i) := by
    simp
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := h 0
    refine ⟨⟨i,(hits _).mp hi⟩,?_⟩
    intro j k
    obtain ⟨u,hu,e⟩ := h j
    obtain ⟨v,hv,f⟩ := h k
    have t : touch (A ∘ w) u v :=
      Finset.not_disjoint_iff.mpr ⟨s,(hits _).mp e,(hits _).mp f⟩
    exact hu.trans ((Quot.sound t).trans hv.symm)
  · rintro ⟨⟨i,e⟩,h⟩ k
    exact ⟨i,h k i,(hits _).mpr e⟩

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.anchored
#print axioms XuGap.ConnectedGas.connected
#print axioms XuGap.ConnectedGas.spread
#print axioms XuGap.ConnectedGas.anchored_iff
#print axioms XuGap.ConnectedGas.single
