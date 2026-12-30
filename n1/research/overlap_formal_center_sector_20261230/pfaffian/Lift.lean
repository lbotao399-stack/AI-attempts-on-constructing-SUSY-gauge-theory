import Ordered

/-! Entry-level bridge. A symmetric-square color vector is stored as
(upper diagonal, normalized off-diagonal, lower diagonal). The constant
factor in the off-diagonal entries can be any scalar for this argument.
The rest of the operator is any function of the signed color transports.
-/
set_option autoImplicit false
namespace Majorana1655

abbrev Axis := Fin 4
abbrev Site (N : Nat) := Axis → Fin N
abbrev Bond (N : Nat) := Site N × Axis
abbrev Fundamental (R : Type) := Fin 2 → Fin 2 → R
abbrev Color (R : Type) := Fin 3 → Fin 3 → R
abbrev Slot (N : Nat) := Site N × Fin 4 × Fin 3

variable {R : Type} [Add R] [Mul R] [Neg R] {N : Nat}

/-- Entries of the representation in the port's orthonormal basis.
The port takes t = sqrt(2). -/
def sym2 (t : R) (a : Fundamental R) : Color R
  | 0, 0 => a 0 0 * a 0 0
  | 0, 1 => t * (a 0 0 * a 0 1)
  | 0, 2 => a 0 1 * a 0 1
  | 1, 0 => t * (a 0 0 * a 1 0)
  | 1, 1 => a 0 0 * a 1 1 + a 0 1 * a 1 0
  | 1, 2 => t * (a 0 1 * a 1 1)
  | 2, 0 => a 1 0 * a 1 0
  | 2, 1 => t * (a 1 0 * a 1 1)
  | 2, 2 => a 1 1 * a 1 1

def flipLift (b : Bond N → Bool) (u : Bond N → Fundamental R) :
    Bond N → Fundamental R := fun e i j => signed (b e) (u e i j)

def hops (t : R) (cut : Site N) (u : Bond N → Fundamental R) :
    Bond N → Color R := fun e i j =>
    signed (decide (e.1 e.2 = cut e.2)) (sym2 t (u e) i j)

theorem sym2_neg (nn : ∀ x y : R, (-x)*(-y) = x*y) (t : R) (a : Fundamental R) :
    sym2 t (fun i j => -a i j) = sym2 t a := by
  funext i j
  match i, j with
  | 0,0 | 0,1 | 0,2 | 1,0 | 1,1 | 1,2 | 2,0 | 2,1 | 2,2 => simp only [sym2, nn]

theorem hops_same (nn : ∀ x y : R, (-x)*(-y) = x*y) (t : R) (cut : Site N)
    (b : Bond N → Bool) (u : Bond N → Fundamental R) :
    hops t cut (flipLift b u) = hops t cut u := by
  funext e i j
  unfold hops
  have he : sym2 t (flipLift b u e) = sym2 t (u e) := by
    cases eq : b e with
    | false => exact congrArg (sym2 t) (by funext i j; simp [flipLift, signed, eq])
    | true =>
      rw [show flipLift b u e = fun i j => -(u e i j) by funext i j; simp [flipLift,signed,eq]]
      exact sym2_neg nn t (u e)
  rw [he]

variable [OfNat R 0] [OfNat R 1]

/-- The consumer takes represented, AP-signed links. The ordered rows
are explicitly pulled back. The result is equality of expansions before
any coefficient extraction or normalization. -/
theorem lift_invariant (nn : ∀ x y : R, (-x)*(-y) = x*y) (t : R) (cut : Site N)
    (b : Bond N → Bool) (u : Bond N → Fundamental R)
    (buildCD : (Bond N → Color R) → Slot N → Slot N → R)
    (C : Slot N → Slot N → R) (d : Nat) (left : Bool)
    (rows rows' : List (Slot N → R)) (normalOrder : List (Slot N))
    (hr : rows' = rows) :
    numerator left (buildCD (hops t cut (flipLift b u))) C d rows' normalOrder =
    numerator left (buildCD (hops t cut u)) C d rows normalOrder := by
  rw [hops_same nn, hr]

end Majorana1655
