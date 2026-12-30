import OsMotionClaim

/-! Intrinsic separation of arbitrary ordered lists with nonempty letter supports. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open GoT OsReflection
namespace GapWords
variable {L : Type}

def earlier (R : Alphabet L) (a b : L) : Prop :=
  ∀ x ∈ R.foot a, ∀ y ∈ R.foot b, x 0 < y 0

def separated (R : Alphabet L) (U : L → Prop) (w : Word R) : Prop :=
  (∀ a ∈ w.val, U a ∧ (R.foot a).Nonempty) ∧
  w.val.Pairwise (fun a b => earlier R a b ∨ earlier R b a)

def Erase (R : Alphabet L) : Prop :=
  ∀ (p q : List L) (a : L), R.admitted (p ++ a :: q) → R.admitted (p ++ q)

def PeelClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} (M : Motion R) (C : ℝ≥0 → Word R → Word R) (U : L → Prop),
    (∀ t w, (C t w).val = translate M (time t) w.val) → Erase R →
    (∀ t a, U a → U (M.move (time t) a)) → ∀ b, separated R U b →
    b = empty R ∨ ∃ (p q : List L) (a : L) (τ : ℝ≥0) (u : Word R),
      b.val = p ++ a :: q ∧ U a ∧ 0 < τ ∧ (∀ x ∈ R.foot a, x 0 < (τ : ℝ)) ∧
      (C τ u).val = p ++ q ∧ separated R U u ∧ u.val.length < b.val.length

#print axioms GapWords.earlier
#print axioms GapWords.separated
#print axioms GapWords.Erase
#print axioms GapWords.PeelClaim
end GapWords
