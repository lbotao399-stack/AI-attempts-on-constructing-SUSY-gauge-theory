import VisibleFlow.Seen
import ReadingFit.Fit

/-! A shift moves the test to a lower profile order. Equality on the joint menu therefore survives every linear combination used in subtraction. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {d t r : ℕ} {b : Bool} {x y : Responses X}
    {B C D E : Family V X}

theorem Seen.shift (e : Seen T d x y) (γ : Multi) :
    Seen T d (ReadingFit.shift γ x) (ReadingFit.shift γ y) := by
  funext i
  change T.read (level i) (ReadingFit.shift γ x (profile i)) =
    T.read (level i) (ReadingFit.shift γ y (profile i))
  rw [shift_at,shift_at]
  split
  · have u : mass (profile i - γ) ≤ mass (profile i) :=
      Finset.sum_le_sum (fun μ _ => Nat.sub_le _ _)
    exact e.point _ (valid i).1 _ ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 u) _).trans (valid i).2)
  · rfl

theorem Seen.difference {u v : Responses X} (e : Seen T d x y) (g : Seen T d u v) :
    Seen T d (x - u) (y - v) := by
  unfold Seen at *
  rw [map_sub,map_sub,e,g]

def Agree (T : Tests X V) (d r : ℕ) (D E : Family V X) :=
  ∀ n, 0 < n → n ≤ r → ∀ v, Seen T d (D n v) (E n v)

def Entries (T : Tests X V) (d : ℕ) (D E : Family V X) (b : Bool) (t : ℕ) :=
  ∀ i : Menu b t, ∀ v, Seen T d (D (level i) v) (E (level i) v)

theorem Agree.full (h : Agree T d r D E) (a : t ≤ r) : Entries T d D E b t :=
  fun i => h _ (valid i).1 ((level_le i).trans a)

theorem Agree.lower (h : Agree T d r D E) : Entries T d D E false (r+1) :=
  fun i => h _ (valid i).1 (Nat.le_of_lt_succ (reduced i))

theorem Entries.span (h : Entries T d D E b t) (v : Inputs V b t) :
    Seen T d (spanMap D b t v) (spanMap E b t v) := by
  simp only [Seen,spanMap,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (h i (v i)).shift (profile i)

end VisibleFlow

#print axioms VisibleFlow.Seen.shift
#print axioms VisibleFlow.Seen.difference
#print axioms VisibleFlow.Agree.full
#print axioms VisibleFlow.Agree.lower
#print axioms VisibleFlow.Entries.span
