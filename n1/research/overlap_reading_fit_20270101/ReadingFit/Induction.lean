import ReadingFit.Assemble

/-! No covariance hypothesis is imposed on the constructed family. A bound on the actual diagonal blocks and covariance of the incoming averages suffice. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable {B D : Family V X} {s : ℕ}

def Tests.symmetry (A : Family V X) (s : ℕ) :=
  ∀ m, 0 < m → m ≤ s → T.intertwines A m

def Tests.correct (A : Family V X) (s : ℕ) :=
  ∀ m, 0 < m → m ≤ s → normalized T.read m (A m) ∧ T.intertwines A m

theorem Tests.available (u : T.correct D s) (e : ∀ i : Menu b d, level i ≤ s) :
    OnMenu T.read D b d ∧ T.allowed D b d :=
  ⟨fun i => normalized_iff.mp (u _ (valid i).1 (e i)).1, fun i => (u _ (valid i).1 (e i)).2⟩

theorem Tests.construct (h : T.works B s) (g : T.symmetry B s) : T.correct (T.build B s) s := by
  induction s with
  | zero => intro m e v; omega
  | succ k ih =>
    have z := ih (fun j v => h j (by omega)) (fun m u e => g m u (by omega))
    obtain ⟨r,t⟩ := T.available (b := false) (d := k+1) z (fun i => Nat.le_of_lt_succ (reduced i))
    intro m u v
    by_cases e : m = k+1
    · subst m
      have p := h k (Nat.lt_succ_self _)
      rw [Tests.intertwines,T.here B p]
      exact ⟨T.next_valid r p,T.next_turn u r t (g _ u v) p⟩
    · have a : m ≤ k := by omega
      rw [Tests.intertwines,T.keep B a]
      exact z m u a

theorem Tests.all_on (h : T.works B s) (g : T.symmetry B s) (a : d ≤ s) (b : Bool) :
    OnMenu T.read (T.build B s) b d ∧ T.allowed (T.build B s) b d :=
  T.available (T.construct h g) (fun i => (level_le i).trans a)

end ReadingFit

#print axioms ReadingFit.Tests.available
#print axioms ReadingFit.Tests.construct
#print axioms ReadingFit.Tests.all_on
