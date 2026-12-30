import Std

/-!
An ordered update of a graph over the occupied range. Identities are
pointwise on arbitrary columns of the full space. A matrix realizing
the wave and its inverse may have complex entries. Only additivity is
needed here. Existence and analytic bounds for the inverse are separate.
-/

namespace OddWave

class Vectors (X : Type) extends Add X, Sub X, Zero X where
  commute (x y : X) : x + y = y + x
  regroup (x y z : X) : (x + y) + z = x + (y + z)
  addZero (x : X) : x + 0 = x
  takeBack (x y : X) : x + y - y = x
  restore (x y : X) : x - y + y = x

open Vectors

variable {X : Type} [Vectors X]

theorem zero_add (x : X) : 0 + x = x := by rw [commute, addZero]

theorem sub_zero (x : X) : x - 0 = x := by
  have h := takeBack x 0
  rwa [addZero] at h

theorem sub_self (x : X) : x - x = 0 := by
  have h := takeBack 0 x
  rwa [zero_add] at h

theorem sub_eq_of_plus (x y z : X) (h : z + y = x) : x - y = z := by
  rw [← h, takeBack]

theorem cancel_tail (x y z : X) : (x + z) - (y + z) = x - y := by
  apply sub_eq_of_plus
  rw [← regroup, restore]

theorem shuffle (a b c d : X) : a + b + (c + d) = a + c + (b + d) := by
  rw [regroup, ← regroup b, commute b c, regroup c, ← regroup]

theorem cancel_head (a b c : X) : (a - b) - (a - c) = c - b := by
  apply sub_eq_of_plus
  have h := shuffle (c - b) (a - c) b c
  rw [restore, restore, commute c a] at h
  have h' := congrArg (fun z => z - c - b) h
  dsimp only at h'
  rw [← regroup, takeBack, takeBack, takeBack] at h'
  exact h'

structure Map (X : Type) [Vectors X] where
  act : X → X
  plus : ∀ x y, act (x + y) = act x + act y

instance : CoeFun (Map X) (fun _ => X → X) := ⟨Map.act⟩

theorem map_zero (A : Map X) : A 0 = 0 := by
  have h := A.plus 0 0
  rw [addZero] at h
  have hh := takeBack (A 0) (A 0)
  rw [← h, sub_self] at hh
  exact hh.symm

theorem map_sub (A : Map X) (x y : X) : A (x - y) = A x - A y := by
  symm
  apply sub_eq_of_plus
  rw [← A.plus, restore]

/-- H is the occupied projector and Y = (I - H) Y H. -/
structure Graph (X : Type) [Vectors X] where
  H : Map X
  Y : Map X
  hh : ∀ x, H (H x) = H x
  supported : ∀ x, Y x = Y (H x) - H (Y (H x))

variable (g : Graph X)

def F : Map X where
  act x := g.H x + g.Y x
  plus x y := by
    rw [g.H.plus, g.Y.plus, shuffle]

theorem eval_F (x : X) : F g x = g.H x + g.Y x := rfl

theorem hy (x : X) : g.H (g.Y x) = 0 := by
  rw [g.supported x, map_sub, g.hh, sub_self]

theorem yh (x : X) : g.Y (g.H x) = g.Y x := by
  have h := g.supported x
  rw [hy, sub_zero] at h
  exact h.symm

theorem hf (x : X) : g.H (F g x) = g.H x := by
  rw [eval_F, g.H.plus, g.hh, hy, addZero]

theorem fh (x : X) : F g (g.H x) = F g x := by
  rw [eval_F, g.hh, yh, eval_F]

theorem ff (x : X) : F g (F g x) = F g x := by
  rw [← fh g (F g x), hf, fh]

def L (R : Map X) (x : X) := g.H (R (F g x))

def moved (R : Map X) (x : X) := F g x + R (F g x)

theorem hl (R : Map X) (x : X) : g.H (L g R x) = L g R x :=
  g.hh _

theorem lh (R : Map X) (x : X) : L g R (g.H x) = L g R x := by
  rw [L, fh, L]

/-- S is the inverse of I + H R F on the full column space. -/
structure Solve (R : Map X) where
  S : Map X
  left : ∀ x, S (x + L g R x) = x
  right : ∀ x, S x + L g R (S x) = x

variable {g} {R T : Map X} (r : Solve g R)

def updated : Map X where
  act x := moved g R (r.S x)
  plus x y := by
    unfold moved
    rw [r.S.plus, (F g).plus, R.plus, shuffle]

def displacement (x : X) := updated r x - g.H x

theorem eval_updated (x : X) : updated r x = moved g R (r.S x) := rfl

/-- F' (I + L) = (I + R) F. -/
theorem update_solve (x : X) :
    updated r (x + L g R x) = F g x + R (F g x) := by
  rw [eval_updated, r.left]
  rfl

theorem commute_h (x : X) : r.S (g.H x) = g.H (r.S x) := by
  have h := congrArg g.H (r.right x)
  rw [g.H.plus, hl, ← lh g R (r.S x)] at h
  exact (congrArg r.S h.symm).trans (r.left _)

theorem h_updated (x : X) : g.H (updated r x) = g.H x := by
  have h := congrArg g.H (r.right x)
  rw [g.H.plus, hl] at h
  rw [eval_updated, moved, g.H.plus, hf]
  exact h

theorem updated_h (x : X) : updated r (g.H x) = updated r x := by
  rw [eval_updated, commute_h, moved, fh, eval_updated, moved]

theorem h_displacement (x : X) : g.H (displacement r x) = 0 := by
  rw [displacement, map_sub, h_updated, g.hh, sub_self]

theorem displacement_h (x : X) : displacement r (g.H x) = displacement r x := by
  rw [displacement, updated_h, g.hh, displacement]

theorem supported_update (x : X) :
    displacement r x = displacement r (g.H x) - g.H (displacement r (g.H x)) := by
  rw [displacement_h, h_displacement, sub_zero]

theorem updated_projection (x : X) : updated r (updated r x) = updated r x := by
  rw [← updated_h r (updated r x), h_updated, updated_h]

theorem fixes_moved (x : X) : updated r (moved g R x) = moved g R x := by
  change updated r (F g x + R (F g x)) = F g x + R (F g x)
  rw [← update_solve r, updated_projection]

theorem update_range (x : X) :
    (∃ y, updated r y = x) ↔ ∃ z, moved g R z = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨r.S y, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, fixes_moved r z⟩

/-- A second updated projector applied after the first discards the
first update, since both share the original right support. -/
theorem cross_update (t : Solve g T) (x : X) :
    updated t (updated r x) = updated t x := by
  rw [← updated_h t (updated r x), h_updated, updated_h]

/-- The secant preserves the order (I - F_T) (R - T) F S_R. -/
theorem secant (t : Solve g T) (x : X) :
    updated r x - updated t x =
      (R (F g (r.S x)) - T (F g (r.S x))) -
      updated t (R (F g (r.S x)) - T (F g (r.S x))) := by
  let v := R (F g (r.S x)) - T (F g (r.S x))
  have hr : updated r x = v + moved g T (r.S x) := by
    unfold v moved
    rw [eval_updated, moved, commute (F g (r.S x)) (T _), ← regroup, restore,
      commute]
  have ht := cross_update r t x
  rw [hr, (updated t).plus, fixes_moved] at ht
  rw [hr, ← ht, cancel_tail]

theorem graph_change (x : X) :
    displacement r x - g.Y x = updated r x - F g x := by
  rw [eval_F, commute (g.H x), ← cancel_tail (displacement r x) (g.Y x) (g.H x)]
  rw [displacement, restore]

/-- Y' - Y = (I - F) R F S, with no commuting factors. -/
theorem update_difference (x : X) :
    displacement r x - g.Y x =
      R (F g (r.S x)) - F g (R (F g (r.S x))) := by
  have h : F g (updated r x) = F g x := by
    rw [← fh g (updated r x), h_updated, fh]
  rw [eval_updated, moved, (F g).plus, ff] at h
  rw [graph_change, ← h, eval_updated, moved, commute (F g (r.S x)),
    commute (F g (r.S x)), cancel_tail]

/-- First variation in the direction A. -/
def linearPart (g : Graph X) (A : Map X) (x : X) := A (F g x) - F g (A (F g x))

theorem linear_add (g : Graph X) (A : Map X) (x y : X) :
    linearPart g A (x + y) = linearPart g A x + linearPart g A y := by
  unfold linearPart
  rw [(F g).plus, A.plus, (F g).plus]
  apply sub_eq_of_plus
  rw [shuffle, restore, restore]

/-- The linear term minus the change is exactly (I - F) R F H R F S.
This factors out two copies of R without any scalar approximation. -/
theorem quadratic_remainder (x : X) :
    linearPart g R x - (displacement r x - g.Y x) =
      linearPart g R (L g R (r.S x)) := by
  have h := linear_add g R (r.S x) (L g R (r.S x))
  rw [r.right] at h
  rw [h, update_difference]
  change linearPart g R (r.S x) + linearPart g R (L g R (r.S x)) -
    linearPart g R (r.S x) = _
  rw [commute, takeBack]

/-- At Y = 0 and A = D - P with D commuting with H, the scalar part
of the wave drops out. The coefficient is -(I - H) P H. -/
theorem flat_wave (g : Graph X) (A D P : Map X)
    (flat : ∀ u, g.Y u = 0)
    (direction : ∀ u, A u = D u - P u)
    (scalarPart : ∀ u, D (g.H u) = g.H (D u)) (x : X) :
    linearPart g A x = g.H (P (g.H x)) - P (g.H x) := by
  have h (u : X) : F g u = g.H u := by rw [eval_F, flat, addZero]
  rw [linearPart, h, h, direction, map_sub, scalarPart, g.hh, cancel_head]

end OddWave
