import ReadingFit.Invisible

/-! The leading coefficient after removal of lower readings is the bare component. This is an equality on each test of curvature and spin, prior to any inverse. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)

theorem Tests.bare_iff (x : Responses X) : readings T.read b d x = 0 ↔
    ∀ a α l, retain b d (T.orders a) α l → T.sample a (x α) l = 0 := by
  rw [T.blind_iff]
  exact forall_congr' fun a => forall_congr' fun α =>
    T.origin.list_iff (lower_closed b d (T.orders a) α) _

theorem Tests.leading_below {x : Responses X} (v : readings T.read false d x = 0)
    (hd : 0 < d) (a : T.probes) (l : Word) (e : curvature (T.orders a) + weight l = d) :
    Below l (tensor T.symbol (T.sample a (x 0))) := by
  subst d
  intro j k u
  exact T.blind_of v a 0 j (before_top ((nonempty _ _).mp hd) j k u)

theorem Tests.leading_bare {x : Responses X} (v : readings T.read false d x = 0)
    (hd : 0 < d) (a : T.probes) (l : Word) (e : curvature (T.orders a) + weight l = d) :
    T.component d a l e (T.read d (x 0)) = T.sample a (x 0) l := by
  rw [T.evaluate _ hd]
  exact T.origin.evaluation ((T.origin.below _ _).mp (T.leading_below v hd a l e))

theorem Tests.leading {x : Responses X} (v : readings T.read false d x = 0)
    (hd : 0 < d) : T.read d (T.turn (x 0)) = T.spin d (T.read d (x 0)) := by
  apply T.check hd
  intro a l e
  rw [T.after _ hd,T.evaluate _ hd,T.evaluate _ hd,T.before]
  exact T.origin.top (T.leading_below v hd a l e)

end ReadingFit

#print axioms ReadingFit.Tests.bare_iff
#print axioms ReadingFit.Tests.leading_below
#print axioms ReadingFit.Tests.leading_bare
#print axioms ReadingFit.Tests.leading
