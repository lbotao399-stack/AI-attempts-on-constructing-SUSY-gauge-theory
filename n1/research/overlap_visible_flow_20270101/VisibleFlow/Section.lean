import ReadingFit.Leading

/-! A lift of the sample action to the given response space, fixing the common sample kernel pointwise. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable (T : Tests X V)

def collect : X →ₗ[ℂ] (T.probes → ArrayRow) := LinearMap.pi T.sample

def choose : LinearMap.range (collect T) →ₗ[ℂ] X :=
  ((collect T).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (collect T).surjective_rangeRestrict)).choose

def split : Module.End ℂ X := (choose T).comp (collect T).rangeRestrict

theorem sample_split (a : T.probes) (x : X) :
    T.sample a (split T x) = T.sample a x := by
  have e : (collect T).rangeRestrict.comp (choose T) = LinearMap.id :=
    ((collect T).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (collect T).surjective_rangeRestrict)).choose_spec
  have u := LinearMap.congr_fun e ((collect T).rangeRestrict x)
  exact congrFun (congrArg Subtype.val u) a

theorem split_eq {x y : X} (e : ∀ a, T.sample a x = T.sample a y) :
    split T x = split T y := by
  exact congrArg (choose T)
    (Subtype.ext (funext e : collect T x = collect T y))

def cycle : Module.End ℂ X := (split T).comp T.turn + (LinearMap.id - split T)

theorem sample_cycle (a : T.probes) (x : X) :
    T.sample a (cycle T x) = rho (T.sample a x) := by
  change T.sample a (split T (T.turn x) + (x - split T x)) = _
  rw [map_add,map_sub,sample_split,sample_split,sub_self,add_zero,T.before]

theorem cycle_fixed {x : X} (e : ∀ a, T.sample a x = 0) : cycle T x = x := by
  have t : split T (T.turn x) = split T x :=
    split_eq T (fun a => by rw [T.before,e,map_zero])
  change split T (T.turn x) + (x - split T x) = x
  rw [t,add_sub_cancel]

end VisibleFlow

#print axioms VisibleFlow.sample_split
#print axioms VisibleFlow.split_eq
#print axioms VisibleFlow.sample_cycle
#print axioms VisibleFlow.cycle_fixed
