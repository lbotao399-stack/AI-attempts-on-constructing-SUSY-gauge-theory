import VisibleFlow.Matrix

/-! A visible transfer has an exact representative on the same vector space. A whole basis of input columns can be tested before any inversion. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d : ℕ} {B C : Family V X}
    {ι : Type} [Fintype ι]

open LevelFlow

def reflects (T : Tests X V) (B : Family V X) (d : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ d → ∀ v, Pass T (T.spin n) (B n) d v

def corrected (T : Tests X V) (B : Family V X) : Family V X :=
  fun n => complete T (T.spin n) (B n)

theorem symmetry (T : Tests X V) (B : Family V X) (d : ℕ) :
    (period T).symmetry (corrected T B) d := by
  intro n p _ v
  exact complete_turn _ _ _ (spin_four T p v)

theorem reflects_iff :
    reflects T B d ↔ Agree T d d B (corrected T B) := by
  unfold reflects Agree corrected
  refine forall_congr' fun n => forall_congr' fun p => forall_congr' fun _ => ?_
  rw [complete_iff T (T.spin n) (B n) (spin_four T p)]
  exact forall_congr' fun _ => ⟨Seen.symm,Seen.symm⟩

theorem reflects.agree (h : reflects T B d) : Agree T d d B (corrected T B) :=
  reflects_iff.mp h

theorem reflects.original (h : T.symmetry B d) : reflects T B d := by
  intro n p a v
  rw [Pass,h _ p a v]
  exact Eq.refl _

theorem reflects.works (h : reflects T B d) :
    T.works B d ↔ (period T).works (corrected T B) d := by
  rw [works_same]
  exact h.agree.works le_rfl

theorem representatives :
    reflects T B d ↔ ∃ C : Family V X,
      Agree T d d B C ∧ (period T).symmetry C d := by
  refine ⟨fun h => ⟨_,h.agree,symmetry T B d⟩,?_⟩
  rintro ⟨C,e,k⟩ n p a v
  have w := (e n p a v).turn
  rw [k n p a v] at w
  exact (same_rotation T d _).symm.trans (w.trans (e n p a _).symm)

end VisibleFlow

#print axioms VisibleFlow.symmetry
#print axioms VisibleFlow.reflects_iff
#print axioms VisibleFlow.reflects.agree
#print axioms VisibleFlow.reflects.original
#print axioms VisibleFlow.reflects.works
#print axioms VisibleFlow.representatives
