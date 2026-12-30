import Std

/-! Checked interface for differentiating the full contact matching program.
The jet relation is supplied with its algebraic laws. The Mathlib adapter
instantiates it by genuine polynomial evaluation and first coefficient. -/
set_option autoImplicit false
namespace Contact1655
variable {R α : Type} [OfNat R 0] [Mul R] [Sub R]

/-- Sum over positions, alternating from + at position zero. -/
def alt (weight : α → R) : List α → (List α → R) → R
  | [], _ => 0
  | a :: l, g => weight a * g l - alt weight l (fun t => g (a :: t))

/-- A partial matching of the reversed equation stack. At each step keep
the next equation or remove it with a partner. Use the stack length as fuel. -/
def normal (H : α → α → R) (raw : List α → R) : Nat → List α → List α → R
  | _, [], keep => raw keep
  | 0, _ :: _, _ => 0
  | n+1, x :: xs, keep =>
    normal H raw n xs (x :: keep) -
    alt (H x) xs (fun t => normal H raw n t keep)

variable [Add R] [Neg R]

structure Rule (J : (R → R) → R → Prop) : Prop where
  const : ∀ a, J (fun _ => a) 0
  plus : ∀ {f g a b}, J f a → J g b → J (fun m => f m + g m) (a+b)
  minus : ∀ {f g a b}, J f a → J g b → J (fun m => f m - g m) (a-b)
  neg : ∀ {f a}, J f a → J (fun m => -f m) (-a)
  times : ∀ {f g a b}, J f a → J g b → J (fun m => f m * g m) (a*g 0 + f 0*b)
  scale : ∀ a {f b}, J f b → J (fun m => a * f m) (a*b)
  unique : ∀ {f a b}, J f a → J f b → a = b

variable {J : (R → R) → R → Prop} (L : Rule J)
include L

theorem alt_change (w dw : α → R) (a da : List α → R) (ws : R → α → R)
    (as' : R → List α → R) (hw : ∀ i, J (fun m => ws m i) (dw i))
    (ha : ∀ t, J (fun m => as' m t) (da t))
    (w0 : ws 0 = w) (a0 : as' 0 = a)
    (sub : ∀ u v r s : R, (u+v)-(r+s) = (u-r)+(v-s))
    (zero : (0:R)+0 = 0) (l : List α) :
    J (fun m => alt (ws m) l (as' m)) (alt dw l a + alt w l da) := by
  subst w a
  induction l generalizing as' da with
  | nil => simp only [alt,zero]; exact L.const 0
  | cons x xs ih =>
    have e := ih (fun t => da (x :: t)) (fun m t => as' m (x :: t))
      (fun t => ha (x :: t))
    have h := L.minus (L.times (hw x) (ha xs)) e
    rw [sub] at h
    exact h

/-- The first summand inside the two alt terms differentiates the contact
itself. The second differentiates the remaining stack, never the removed pair. -/
def dNormal (H dH : α → α → R) (raw draw : List α → R) :
    Nat → List α → List α → R
  | _, [], keep => draw keep
  | 0, _ :: _, _ => 0
  | n+1, x :: xs, keep =>
    dNormal H dH raw draw n xs (x :: keep) -
      (alt (dH x) xs (fun t => normal H raw n t keep) +
       alt (H x) xs (fun t => dNormal H dH raw draw n t keep))

theorem normal_change (H : R → α → α → R) (dH : α → α → R)
    (raw : R → List α → R) (draw : List α → R)
    (hH : ∀ x y, J (fun m => H m x y) (dH x y))
    (hraw : ∀ keep, J (fun m => raw m keep) (draw keep))
    (sub : ∀ u v r s : R, (u+v)-(r+s) = (u-r)+(v-s))
    (zero : (0:R)+0 = 0) (n : Nat) (xs keep : List α) :
    J (fun m => normal (H m) (raw m) n xs keep)
      (dNormal (H 0) dH (raw 0) draw n xs keep) := by
  induction n generalizing xs keep with
  | zero =>
    cases xs with
    | nil => exact hraw keep
    | cons _ _ => exact L.const 0
  | succ n ih =>
    cases xs with
    | nil => exact hraw keep
    | cons x xs =>
      exact L.minus (ih xs (x :: keep))
        (alt_change L _ _ _ _ (fun m => H m x) (fun m t => normal (H m) (raw m) n t keep)
          (hH x) (fun t => ih t keep) rfl rfl sub zero xs)

theorem alt_fixed (w : α → R) (a : R → List α → R) (da : List α → R)
    (ha : ∀ t, J (fun m => a m t) (da t)) (l : List α) :
    J (fun m => alt w l (a m)) (alt w l da) := by
  induction l generalizing a da with
  | nil => exact L.const 0
  | cons x xs ih =>
    exact L.minus (L.scale (w x) (ha xs))
      (ih (fun m t => a m (x::t)) (fun t => da (x::t)) (fun t => ha (x::t)))

/-- Mixed contractions in field order. -/
def mixed (M : α → α → R) : List α → List α → (List α → R) → R
  | [], os, f => f os
  | x :: xs, os, f => -alt (M x) os (fun t => mixed M xs t f)

theorem mixed_change (w : α → α → R) (a : R → List α → R) (da : List α → R)
    (ha : ∀ t, J (fun m => a m t) (da t)) (xs os : List α) :
    J (fun m => mixed w xs os (a m)) (mixed w xs os da) := by
  induction xs generalizing os with
  | nil => exact ha os
  | cons x xs ih =>
    exact L.neg (alt_fixed L (w x) (fun m t => mixed w xs t (a m))
      (fun t => mixed w xs t da) ih os)

theorem identify (f g : R → R) (df dg : R)
    (hf : J f df) (hg : J g dg) (eq : ∀ m, f m = g m) : df = dg := by
  rw [show f = g from funext eq] at hf
  exact L.unique hf hg

end Contact1655
