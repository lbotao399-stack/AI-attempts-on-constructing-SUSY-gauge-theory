import PhysicalKeys.Agreement

/-! An assignment outside the embedded word contains a send to an absent key. The corresponding occurrence has a zero open entry and a zero row and column. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

theorem absent (τ : assignment A C k key) (bad : τ ∉ Set.range (expand A C k key)) :
    ∃ i, ∃ p : sends C k (key i), τ i = Sum.inr (Sum.inr p) ∧ p.1 ∉ Set.range key := by
  by_contra! no
  apply bad
  have per (i : Fin n) : ∃ t, liftLabel A C k key i t = τ i := by
    rcases e : τ i with r | (p | ⟨j,q⟩)
    · exact ⟨Sum.inl r,rfl⟩
    · exact ⟨Sum.inr (Sum.inl p),rfl⟩
    · obtain ⟨u,eq⟩ := no i ⟨j,q⟩ e
      change key u = j at eq
      subst j
      exact ⟨Sum.inr (Sum.inr ⟨u,q⟩),rfl⟩
  choose t ht using per
  exact ⟨t,funext ht⟩

def outgoing [DecidableEq Y] (τ : assignment A C k key) (x : Ω) (i : Fin n) (y : Y) :=
  openRead A C k x (key i) y (τ i)

def paired (τ : assignment A C k key) (x : Ω) (i j : Fin n) :=
  pairRead A C k x (key i) (key j) (τ i) (τ j)

theorem absent_zero [DecidableEq Y] (τ : assignment A C k key)
    (bad : τ ∉ Set.range (expand A C k key)) (x : Ω) :
    ∃ i, (∀ y, outgoing A C k key τ x i y = 0) ∧
      (∀ j, paired A C k key τ x i j = 0) ∧ (∀ j, paired A C k key τ x j i = 0) := by
  obtain ⟨i,p,e,hp⟩ := absent A C k key τ bad
  refine ⟨i,?_,?_,?_⟩
  · intro y
    rw [outgoing,e]
    rfl
  · intro j
    have ne : key j ≠ p.1 := fun eq => hp ⟨j,eq⟩
    simp [paired,e,pairRead,ne]
  · intro j
    rw [paired,e]
    rcases τ j with r | (q | t) <;> simp [pairRead,shortTag]

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.absent
#print axioms XuGap.PhysicalKeys.outgoing
#print axioms XuGap.PhysicalKeys.paired
#print axioms XuGap.PhysicalKeys.absent_zero
