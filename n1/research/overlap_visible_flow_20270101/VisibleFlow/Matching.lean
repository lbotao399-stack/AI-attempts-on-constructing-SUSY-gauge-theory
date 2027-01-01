import VisibleFlow.Shift
import ReadingFit.Diagonal

/-! The entire matching problem depends only on the retained coefficients. These identities hold even before a diagonal pivot has been proved invertible. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}

theorem Entries.response (h : Entries T d D E b t) (a : t ≤ d) :
    matrix T.read D b t = matrix T.read E b t :=
  LinearMap.ext fun v => (h.span v).list a

theorem Entries.fit_same (h : Entries T d D E b t) (a : t ≤ d) :
    fit T.read D b t = fit T.read E b t := by
  rw [fit,fit,h.response a]

theorem Entries.fit_at (h : Entries T d D E b t) (a : t ≤ d) (e : Seen T d x y) :
    fit T.read D b t x = fit T.read E b t y := by
  rw [h.fit_same a,fit,LinearMap.comp_apply,LinearMap.comp_apply,e.list a]

theorem Entries.subtract (h : Entries T d D E b t) (a : t ≤ d) (e : Seen T d x y) :
    Seen T d (remove T.read D b t x) (remove T.read E b t y) := by
  change Seen T d (x - spanMap D b t (fit T.read D b t x))
    (y - spanMap E b t (fit T.read E b t y))
  rw [h.fit_at a e]
  exact e.difference (h.span _)

variable {F G : V t →ₗ[ℂ] Responses X}

theorem Entries.pivot (h : Entries T d D E false t) (p : 0 < t) (a : t ≤ d)
    (u : ∀ v, Seen T d (F v) (G v)) :
    T.diagonal D t F = T.diagonal E t G := by
  apply LinearMap.ext
  intro v
  exact (h.subtract a (u v)).point _ p 0 (by rw [mass_zero]; simpa using a)

theorem Entries.blocks (h : Entries T d D E false t) (a : t ≤ d)
    (u : ∀ v, Seen T d (F v) (G v)) :
    T.lower D t F = T.lower E t G :=
  LinearMap.ext fun v => h.fit_at a (u v)

end VisibleFlow

#print axioms VisibleFlow.Entries.response
#print axioms VisibleFlow.Entries.fit_same
#print axioms VisibleFlow.Entries.fit_at
#print axioms VisibleFlow.Entries.subtract
#print axioms VisibleFlow.Entries.pivot
#print axioms VisibleFlow.Entries.blocks
