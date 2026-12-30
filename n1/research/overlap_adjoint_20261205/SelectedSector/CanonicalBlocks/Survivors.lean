import CanonicalBlocks.Normal

/-! A nonzero normal read keeps a prefix of the ordered orientations at that mode. Taking the half contact instead keeps no orientations. Both alternatives preserve parity. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open Normal

def orientations : Normal → List Bool
  | zero => []
  | unit => []
  | creation => [true]
  | erasure => [false]
  | createErase => [true,false]
  | eraseCreate => [false,true]

theorem orientation_step (b : Bool) (k : Normal) (h : nextMode b k ≠ zero) :
    k ≠ zero ∧ orientations (nextMode b k) <+: b::orientations k ∧
      (orientations (nextMode b k)).length % 2 = ((orientations k).length+1) % 2 := by
  cases b <;> cases k <;> simp [nextMode,orientations,List.prefix_iff_eq_take] at h ⊢

theorem orientation_order (w : List Bool) (h : normal w ≠ zero) :
    orientations (normal w) <+: w ∧ (orientations (normal w)).length % 2 = w.length % 2 := by
  induction w with
  | nil => exact ⟨List.prefix_refl _,rfl⟩
  | cons b w ih =>
    obtain ⟨e,p,t⟩ := orientation_step b (normal w) h
    obtain ⟨⟨l,hp⟩,e'⟩ := ih e
    refine ⟨p.trans ⟨l,?_⟩,?_⟩
    · rw [List.cons_append,hp]
    · rw [normal,List.length_cons,t]
      omega

theorem term_form {F : Type} (i : F) (k : Normal) {t : ℂ × List (F × Bool)}
    (h : t ∈ terms i k) :
    k ≠ zero ∧ t.2 <+: (orientations k).map (Prod.mk i) ∧ t.2.Nodup ∧
      t.2.length % 2 = (orientations k).length % 2 := by
  cases k <;> simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at h
  · subst t; simp [orientations]
  · subst t; simp [orientations]
  · subst t; simp [orientations]
  · rcases h with rfl | rfl <;> simp [orientations,List.prefix_iff_eq_take]
  · rcases h with rfl | rfl <;> simp [orientations,List.prefix_iff_eq_take]

theorem first_orientations {F : Type} (i : F) (w : List Bool) {t : ℂ × List (F × Bool)}
    (h : t ∈ terms i (normal w)) :
    t.2 <+: w.map (Prod.mk i) ∧ t.2.Nodup ∧ t.2.length % 2 = w.length % 2 := by
  obtain ⟨ne,p,nod,par⟩ := term_form i _ h
  obtain ⟨q,e⟩ := orientation_order w ne
  exact ⟨p.trans (q.map _),nod,par.trans e⟩

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.orientations
#print axioms XuGap.CanonicalBlocks.orientation_step
#print axioms XuGap.CanonicalBlocks.orientation_order
#print axioms XuGap.CanonicalBlocks.term_form
#print axioms XuGap.CanonicalBlocks.first_orientations
