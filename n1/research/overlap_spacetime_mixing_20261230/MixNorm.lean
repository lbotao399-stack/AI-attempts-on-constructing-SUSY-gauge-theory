import MixShift
import OddBound

/-!
# One energy seminorm controls a whole translated word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open OddLocal

theorem bound (s : SYM T) (l : List (T.L × Test)) (k : ℕ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : T.U.smooth, p T k (word T l v) ≤ C * p T n v := by
  induction l generalizing k with
  | nil => exact ⟨k,1,one_pos,fun v => by simp [word]⟩
  | cons a l ih =>
    obtain ⟨N,z⟩ := s.field_bound a.1
    obtain ⟨c,S,h⟩ := z k
    obtain ⟨n,C,d,u⟩ := ih (k+N)
    let b := c * S.sup (schwartzSeminormFamily ℂ E4 ℂ) a.2
    refine ⟨n,(|b|+1)*C, by positivity, fun v => ?_⟩
    change p T k (T.field a.1 a.2 (word T l v)) ≤ _
    rw [mul_assoc]
    exact (h a.2 (word T l v)).trans
      (mul_le_mul (show b ≤ |b|+1 by linarith [le_abs_self b]) (u v)
        (norm_nonneg _) (by positivity))

theorem uniform_bound (s : SYM T) (l : List (T.L × Test)) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x : E4) (v : T.U.smooth),
      ‖(shifted T (word T l) x v : T.H)‖ ≤ C * p T n v := by
  obtain ⟨n,C,j,d⟩ := bound s l 0
  refine ⟨n,C,j,fun x v => ?_⟩
  rw [← p0,shifted_eq,move_p]
  exact (d _).trans_eq (congrArg (fun a => C * a) (move_p v (-x) n))

#print axioms SpacetimeMixing.bound
#print axioms SpacetimeMixing.uniform_bound
end SpacetimeMixing
