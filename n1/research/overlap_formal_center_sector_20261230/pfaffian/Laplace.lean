import Ordered

/-! Consumer theorem for any ordered Laplace expansion. Only the empty
value, admissible-list closure and the single-row recursion are inputs.
In particular the sign of the vacuum is not a square-root choice. -/
set_option autoImplicit false
namespace Majorana1655
variable {I R : Type} [Add R] [Sub R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]

structure EvalLaws (R : Type) [Add R] [Sub R] [Mul R] [OfNat R 0] [OfNat R 1]
    : Prop extends Laws R where
  mul_one : ∀ x : R, x*1=x
  add_mul : ∀ x y z : R, (x+y)*z=x*z+y*z
  mul_assoc : ∀ x y z : R, (x*y)*z=x*(y*z)
  mul_comm : ∀ x y : R, x*y=y*x

def powers (m : R) : Nat → R
  | 0 => 1
  | k+1 => powers m k * m

def sumOver {X : Type} (xs : List X) (g : X → R) : R :=
  xs.foldr (fun x a => g x + a) 0

theorem rest_size {xs : List I} {c : Choice I} (h : c ∈ choices xs) :
    c.rest.length + 1 = xs.length := by
  induction xs generalizing c with
  | nil => simp [choices] at h
  | cons x xs ih =>
    rw [choices, List.mem_cons] at h
    rcases h with h|h
    · subst c; rfl
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact congrArg Nat.succ (ih ha)

omit [Neg R] in
theorem mass_scale (L : EvalLaws R) {d} (p : Expansion R d) (g : Nat → R) (m : R) :
    mass p (fun k => g k * m) = mass p g * m := by
  induction p generalizing g with
  | leaf w => exact (L.mul_assoc _ _ _).symm
  | plus a b ia ib => rw [mass, ia, ib, mass, L.add_mul]
  | edge a c p ih =>
    rw [mass, ih, show up (fun k => g k * m) = fun k => up g k * m by rfl,
      ih, mass, L.add_mul, L.mul_assoc a, L.mul_assoc (c-a)]

omit [Neg R] in
theorem eval_edge (L : EvalLaws R) {d} (p : Expansion R d) (a c m : R) :
    mass (.edge a c p) (powers m) =
    (a + (c-a)*m) * mass p (powers m) := by
  rw [mass, show up (powers m) = fun k => powers m k * m by rfl,
      mass_scale L, L.add_mul, L.mul_assoc (c-a), L.mul_comm m]

omit [Neg R] in
theorem eval_sum (L : EvalLaws R) {d} {X : Type} (xs : List X)
    (f : X → Expansion R d) (m : R) (v : X → R)
    (h : ∀ x, x ∈ xs → mass (f x) (powers m) = v x) :
    mass (combine (xs.map f)) (powers m) = sumOver xs v := by
  have z (q : Nat) : mass (empty (R:=R) q) (powers m) = 0 := by
    induction q with
    | zero => exact L.mul_one 0
    | succ q iq => rw [empty, eval_edge L, iq, L.mul_zero]
  induction xs with
  | nil => exact z d
  | cons x xs ih =>
    change mass (f x) (powers m) + mass (combine (xs.map f)) (powers m) = v x + sumOver xs v
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Instantiate valid by strictly increasing slot lists. read xs w is w
times the unnormalized Fock minor of the affine matrix on those slots. -/
structure LaplaceInput (A C : I → I → R) (m : R) (valid : List I → Prop)
    (read : List I → R → R) : Prop where
  erase : ∀ x xs, valid (x::xs) → ∀ c ∈ choices xs, valid c.rest
  base : ∀ w, read [] w = w
  row : ∀ x xs, valid (x::xs) → ∀ w, read (x::xs) w = sumOver (choices xs) fun c =>
      (A x c.slot + (C x c.slot - A x c.slot)*m) * read c.rest (signed c.odd w)

theorem laplace_eval (L : EvalLaws R) (A C : I → I → R) (m : R)
    (valid : List I → Prop) (read : List I → R → R)
    (input : LaplaceInput A C m valid read) (d : Nat) (xs : List I)
    (hx : valid xs) (len : xs.length = 2*d) (w : R) :
    mass (minor A C d xs w) (powers m) = read xs w := by
  induction d generalizing xs w with
  | zero =>
    have he : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rw [input.base]
    exact L.mul_one w
  | succ d ih =>
    cases xs with
    | nil => change 0 = 2*(d+1) at len; omega
    | cons x xs =>
      rw [input.row x xs hx, minor]
      apply eval_sum L
      intro c hc
      have hs := rest_size hc
      simp only [List.length_cons] at len
      rw [eval_edge L, ih c.rest (input.erase x xs hx c hc) (by omega)]

/-- The consumer now needs only its usual ordered one-row rule. -/
theorem laplace_saturation (L : EvalLaws R) (A C : I → I → R) (m : R)
    (valid : List I → Prop) (read : List I → R → R)
    (input : LaplaceInput A C m valid read) (d : Nat) (xs : List I)
    (hx : valid xs) (len : xs.length = 2*d) (w : R) :
    read xs w = saturation (minor A C d xs w) (fun j => diffs (d-j) (powers m) j) := by
  rw [← laplace_eval L A C m valid read input d xs hx len w, mass_transform L.toLaws]

end Majorana1655
