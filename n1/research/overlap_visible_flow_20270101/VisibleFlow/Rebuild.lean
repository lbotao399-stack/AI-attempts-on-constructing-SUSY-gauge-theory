import VisibleFlow.Matching
import ReadingFit.Induction

/-! The two recursions take the same inverse branch at every weight, even when earlier pivots failed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}

theorem install_same (a : t ≤ d) (p : 0 < t)
    (h : Entries T d D E false t) (e : ∀ v, Seen T d (B t v) (C t v)) (v : V t) :
    Seen T d (T.install B D t v) (T.install C E t v) := by
  have q := h.pivot p a e
  by_cases f : Bijective (T.diagonal D t (B t))
  · have g : Bijective (T.diagonal E t (C t)) := q ▸ f
    obtain ⟨x,rfl⟩ := f.2 v
    rw [Tests.install,dif_pos f,Tests.install,dif_pos g,T.next_at,q,T.next_at]
    exact h.subtract a (e x)
  · have g : ¬Bijective (T.diagonal E t (C t)) := q ▸ f
    rw [Tests.install,dif_neg f,Tests.install,dif_neg g]
    exact Eq.refl _

theorem Agree.truncate (h : Agree T d r B C) (k : t ≤ r) : Agree T d t B C :=
  fun n p a => h n p (a.trans k)

theorem Agree.build (h : Agree T d r B C) (a : r ≤ d) :
    Agree T d r (T.build B r) (T.build C r) := by
  induction r with
  | zero => intro n p k; omega
  | succ r ih =>
    have b := ih (h.truncate (Nat.le_succ _)) (by omega)
    intro n p u
    by_cases k : n = r+1
    · subst n
      rw [Tests.build,Function.update_self,Tests.build,Function.update_self]
      exact install_same a p b.lower (h _ p u)
    · have l : n ≤ r := by omega
      rw [T.keep B l,T.keep C l]
      exact b _ p l

theorem Agree.works (h : Agree T d r B C) (a : r ≤ d) :
    T.works B r ↔ T.works C r := by
  apply forall_congr' fun k => forall_congr' fun p => ?_
  have c := (h.truncate (Nat.le_of_lt p)).build ((Nat.le_of_lt p).trans a)
  have e := c.lower.pivot (Nat.succ_pos k) ((Nat.succ_le_of_lt p).trans a)
    (h _ (Nat.succ_pos k) p)
  rw [e]

end VisibleFlow

#print axioms VisibleFlow.install_same
#print axioms VisibleFlow.Agree.truncate
#print axioms VisibleFlow.Agree.build
#print axioms VisibleFlow.Agree.works
