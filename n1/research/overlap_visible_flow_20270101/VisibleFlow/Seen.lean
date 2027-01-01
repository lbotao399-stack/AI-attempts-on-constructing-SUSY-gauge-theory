import VisibleFlow.Period

/-! Exactly the information in a complete menu. The equivalence includes the constant spinor slots of each allowed curvature sample. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable (T : Tests X V)
variable {d t : ℕ} {b : Bool} {x y z : Responses X}

def Seen (d : ℕ) (x y : Responses X) :=
  readings T.read true d x = readings T.read true d y

theorem seen_iff :
    Seen T d x y ↔
    ∀ a α l, retain true d (T.orders a) α l → T.sample a (x α) l = T.sample a (y α) l := by
  rw [Seen,← sub_eq_zero,← map_sub,T.bare_iff]
  simp only [Pi.sub_apply,map_sub,sub_eq_zero]

theorem same_rotation (d : ℕ) (x : Responses X) :
    Seen T d ((period T).act x) (T.act x) := by
  apply (seen_iff T).mpr
  intro a α l _
  change T.sample a (cycle T (x α)) l = T.sample a (T.turn (x α)) l
  rw [sample_cycle,T.before]

variable {T}

theorem Seen.symm (e : Seen T d x y) : Seen T d y x := Eq.symm e

theorem Seen.trans (e : Seen T d x y) (f : Seen T d y z) : Seen T d x z := Eq.trans e f

theorem Seen.rotate (e : Seen T d x y) : Seen T d (T.act x) (T.act y) := by
  rw [Seen,← sub_eq_zero,← map_sub] at e ⊢
  rw [← map_sub]
  exact T.rotate e

theorem Seen.turn (e : Seen T d x y) :
    Seen T d ((period T).act x) ((period T).act y) :=
  (same_rotation T d x).trans (e.rotate.trans (same_rotation T d y).symm)

theorem Seen.point (e : Seen T d x y) (n : ℕ) (h : 0 < n) (α : Multi)
    (a : n + 2 * mass α ≤ d) : T.read n (x α) = T.read n (y α) :=
  congrFun (show readings T.read true d x = readings T.read true d y from e)
    (⟨(n,α),h,a,Or.inl rfl⟩ : Menu true d)

theorem Seen.list (e : Seen T d x y) (a : t ≤ d) :
    readings T.read b t x = readings T.read b t y :=
  funext fun i => e.point _ (valid i).1 _ ((valid i).2.trans a)

end VisibleFlow

#print axioms VisibleFlow.seen_iff
#print axioms VisibleFlow.same_rotation
#print axioms VisibleFlow.Seen.symm
#print axioms VisibleFlow.Seen.trans
#print axioms VisibleFlow.Seen.rotate
#print axioms VisibleFlow.Seen.turn
#print axioms VisibleFlow.Seen.point
#print axioms VisibleFlow.Seen.list
