import ReadingFit.Induction

/-! The common family solves the projected matching system at every smaller cutoff. Its diagonal and lower transition coefficients intertwine separately. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable {B D : Family V X} {s : ℕ}

theorem Tests.expand (h : T.works B s) {k : ℕ} (e : k < s) (v : V (k+1)) :
    B (k+1) v =
      spanMap (T.build B s) false (k+1) (T.lower (T.build B k) (k+1) (B (k+1)) v) +
      T.build B s (k+1) (T.diagonal (T.build B k) (k+1) (B (k+1)) v) := by
  have a : spanMap (T.build B s) false (k+1) = spanMap (T.build B k) false (k+1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [insert,insert,T.coherent B (Nat.le_of_lt_succ (reduced i)) e.le]
  rw [a,T.coherent B le_rfl e,T.here B (h k e),T.next_at]
  exact T.split _ _ _

theorem Tests.matrices (h : T.works B s) (g : T.symmetry B s) {k : ℕ} (e : k < s)
    (v : V (k+1)) :
    T.lower (T.build B k) (k+1) (B (k+1)) (T.spin (k+1) v) =
      T.charge false (k+1) (T.lower (T.build B k) (k+1) (B (k+1)) v) ∧
    T.diagonal (T.build B k) (k+1) (B (k+1)) (T.spin (k+1) v) =
      T.spin (k+1) (T.diagonal (T.build B k) (k+1) (B (k+1)) v) := by
  have a : T.works B k := fun _ j => h _ (j.trans e)
  have c : T.symmetry B k := fun _ z j => g _ z (j.trans e.le)
  obtain ⟨r,t⟩ := T.available (b := false) (d := k+1) (T.construct a c)
    (fun i => Nat.le_of_lt_succ (reduced i))
  have u := g _ (Nat.succ_pos k) e
  exact ⟨T.lower_turn r t u v,T.diagonal_turn (Nat.succ_pos k) r t u v⟩

theorem Tests.common (B : Family V X) (a : d ≤ s) :
    fit T.read (T.build B s) b d = fit T.read (T.build B d) b d := by
  have f : spanMap (T.build B s) b d = spanMap (T.build B d) b d := by
    apply Finset.sum_congr rfl
    intro i _
    rw [insert,insert,T.coherent B (level_le i) a]
  simp only [fit,matrix,f]

end ReadingFit

#print axioms ReadingFit.Tests.expand
#print axioms ReadingFit.Tests.matrices
#print axioms ReadingFit.Tests.common
