import ReadingFit.Tests

/-! The reading map need not intertwine the rotation. Its joint kernel is nevertheless invariant on both menus. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)

def Tests.act : Module.End ℂ (Responses X) := LinearMap.pi fun α => T.turn.comp (LinearMap.proj α)

def Tests.charge (b : Bool) (d : ℕ) : Module.End ℂ (Inputs V b d) :=
  LinearMap.pi fun i => (T.spin (level i)).comp (LinearMap.proj i)

def Tests.blind (b : Bool) (d : ℕ) (x : Responses X) :=
  ∀ a α l, retain b d (T.orders a) α l → tensor T.symbol (T.sample a (x α)) l = 0

theorem Tests.blind_of {x : Responses X} (h : readings T.read b d x = 0) :
    T.blind b d x := by
  intro a α l e
  let i : Menu b d := ⟨(curvature (T.orders a) + weight l,α),(accept_iff _ _ _ _ _).mpr e⟩
  have z : T.read (level i) (x α) = 0 := congrFun h i
  rw [← T.evaluate (level i) (valid i).1 a l rfl,z,map_zero]

theorem Tests.blind_iff (x : Responses X) :
    readings T.read b d x = 0 ↔ T.blind b d x := by
  refine ⟨T.blind_of,fun h => ?_⟩
  funext i
  change T.read (level i) (x (profile i)) = 0
  apply T.separate _ (valid i).1
  intro a l e
  rw [T.evaluate _ (valid i).1]
  apply h
  rw [← accept_iff,e]
  exact i.2

theorem Tests.rotate {x : Responses X} (h : readings T.read b d x = 0) :
    readings T.read b d (T.act x) = 0 := by
  apply (T.blind_iff _).mpr
  intro a α l hl
  change tensor T.symbol (T.sample a (T.turn (x α))) l = 0
  rw [T.before]
  exact T.origin.rotate_list (lower_closed b d (T.orders a) α) (T.blind_of h a α) l hl

end ReadingFit

#print axioms ReadingFit.Tests.blind_of
#print axioms ReadingFit.Tests.blind_iff
#print axioms ReadingFit.Tests.rotate
