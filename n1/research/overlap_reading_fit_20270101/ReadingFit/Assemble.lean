import ReadingFit.Normalized

/-! Ascending field weights. An auxiliary branch makes the construction total. At every successful weight only the inverse branch is used. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable (B : Family V X)
open scoped Classical

def Tests.install (D : Family V X) (d : ℕ) : V d →ₗ[ℂ] Responses X :=
  if u : Bijective (T.diagonal D d (B d)) then T.next u else 0

def Tests.build : ℕ → Family V X
  | 0 => fun _ => 0
  | k+1 => Function.update (build k) (k+1) (T.install B (build k) (k+1))

def Tests.works (s : ℕ) : Prop :=
  ∀ k, k < s → Bijective (T.diagonal (T.build B k) (k+1) (B (k+1)))

theorem Tests.here {k : ℕ} (u : Bijective (T.diagonal (T.build B k) (k+1) (B (k+1)))) :
    T.build B (k+1) (k+1) = T.next u := by
  rw [Tests.build,Function.update_self,Tests.install,dif_pos u]

theorem Tests.keep {m k : ℕ} (u : m ≤ k) :
    T.build B (k+1) m = T.build B k m := by
  rw [Tests.build,Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ.mpr u))]

theorem Tests.coherent {m k j : ℕ} (v : m ≤ k) (h : k ≤ j) :
    T.build B j m = T.build B k m := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ i s ih => exact (T.keep B (v.trans s)).trans ih

end ReadingFit

#print axioms ReadingFit.Tests.here
#print axioms ReadingFit.Tests.keep
#print axioms ReadingFit.Tests.coherent
