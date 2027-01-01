import VisibleFlow.Steps

/-! For every normalized incoming family the pivot is identity and every subtraction vanishes, without any rotation hypothesis. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}
open LevelFlow

theorem normalized_rest (h : normalized T.read t (B t)) (v : V t) :
    T.lower D t (B t) v = 0 := by
  change solve _ _ (readings T.read false t (B t v)) = _
  rw [h.2,map_zero]

theorem normalized_lead (h : normalized T.read t (B t)) (v : V t) :
    T.diagonal D t (B t) v = v := by
  have e : fit T.read D false t (B t v) = 0 := normalized_rest (D := D) h v
  change T.read t ((B t v - spanMap D false t (fit T.read D false t (B t v))) 0) = v
  rw [e,map_zero,sub_zero,h.1]

theorem normalized_works (h : ∀ n, 0 < n → n ≤ d → normalized T.read n (B n)) :
    T.works B d := by
  intro k e
  have a : T.diagonal (T.build B k) (k+1) (B (k+1)) = LinearMap.id :=
    LinearMap.ext (normalized_lead (h (k+1) k.succ_pos e))
  rw [a]
  exact bijective_id

theorem normalized_build (h : ∀ n, 0 < n → n ≤ d → normalized T.read n (B n))
    (p : 0 < t) (a : t ≤ d) : T.build B d t = B t := by
  cases t with
  | zero => omega
  | succ t =>
    have e := h _ p a
    apply LinearMap.ext
    intro v
    have z := T.expand (normalized_works h) a v
    rw [normalized_rest e,normalized_lead e,map_zero,zero_add] at z
    exact z.symm

end VisibleFlow

#print axioms VisibleFlow.normalized_rest
#print axioms VisibleFlow.normalized_lead
#print axioms VisibleFlow.normalized_works
#print axioms VisibleFlow.normalized_build
