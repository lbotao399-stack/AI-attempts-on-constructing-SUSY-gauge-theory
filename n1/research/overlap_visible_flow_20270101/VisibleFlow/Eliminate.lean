import VisibleFlow.Identity

/-! Once the lower columns are normalized, diagonal extraction removes any of their unshifted multiples. The multiple need not transform covariantly. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}

theorem span_entry (D : Family V X) (i : Menu b t) (v : V (level i)) :
    spanMap D b t (Pi.single i v) = insert D i v := by
  rw [spanMap,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_eq_same]
  · intro j _ k
    rw [LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_eq_of_ne k,map_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem component {n : ℕ} (p : 0 < n) (h : n < t) (D : Family V X) (v : V n) :
    ∃ z, spanMap D false t z = D n v := by
  let i : Menu false t := ⟨(n,0),p,by simpa [mass_zero] using h.le,Or.inr (Or.inr h)⟩
  refine ⟨Pi.single i v,?_⟩
  rw [span_entry]
  exact no_shift _

theorem eliminate {n : ℕ} (p : 0 < n) (a : n < t) (u : OnMenu T.read D false t)
    (c : normalized T.read t (C t)) (v : V t) (w : V t) (m : V n)
    (e : B t v = C t w + D n m) :
    T.diagonal D t (B t) v = w := by
  obtain ⟨z,k⟩ := component p a D m
  have g : z = fit T.read D false t (B t v) := by
    apply u.unique.mp
    rw [e,map_add,c.2,zero_add,k]
  change T.read t ((B t v - spanMap D false t (fit T.read D false t (B t v))) 0) = w
  rw [← g,k,e,add_sub_cancel_right,c.1]

end VisibleFlow

#print axioms VisibleFlow.span_entry
#print axioms VisibleFlow.component
#print axioms VisibleFlow.eliminate
