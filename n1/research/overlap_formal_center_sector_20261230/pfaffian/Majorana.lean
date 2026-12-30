import Std
/-!
# Ordered matching algebra for one Majorana field

An edge carries (Aᵢⱼ,Cᵢⱼ) with A=CD. A degree d term has d unfilled pairs.
The scalar at a leaf includes the matching and insertion signs. All sums at
one level have the same d. A coefficient functional is tested against an
arbitrary sequence g. In particular, a Kronecker delta reads one coefficient.
-/
set_option autoImplicit false
namespace Majorana1655

inductive Expansion (R : Type) : Nat → Type
  | leaf (weight : R) : Expansion R 0
  | plus {d} (l r : Expansion R d) : Expansion R d
  | edge {d} (a c : R) (p : Expansion R d) : Expansion R (d+1)

variable {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 0] [OfNat R 1]

/-- The only algebraic premises. These can be instantiated over ℂ by ring laws. -/
structure Laws (R : Type) [Add R] [Sub R] [Mul R] [OfNat R 0] : Prop where
  mul_sub : ∀ x y z : R, x * (y-z) = x*y - x*z
  sub_mul : ∀ x y z : R, (x-y) * z = x*z - y*z
  swap : ∀ x y z w : R, (x-y) + (z-w) = (x+z) - (y+w)
  move : ∀ x y z : R, x + (y-z) = (x-z) + y
  sub_zero : ∀ x : R, x-0=x
  sub_add : ∀ x y z : R, (x-y)-z = x-(y+z)
  zero_add : ∀ x : R, 0+x=x
  add_zero : ∀ x : R, x+0=x
  sub_cancel : ∀ x y : R, (x-y)+y=x
  mul_zero : ∀ x : R, x*0=0
  mul_add : ∀ x y z : R, x*(y+z)=x*y+x*z
  assoc : ∀ x y z : R, x+(y+z)=(x+y)+z
  commute : ∀ x y : R, x+y=y+x

def up (g : Nat → R) : Nat → R := fun i => g (i+1)
def delta (g : Nat → R) : Nat → R := fun i => g i - g (i+1)
def diffs : Nat → (Nat → R) → Nat → R
  | 0, g => g
  | n+1, g => diffs n (delta g)

omit [Add R] [Mul R] [OfNat R 0] [OfNat R 1] in
theorem up_diffs (n : Nat) (g : Nat → R) :
    diffs n (up g) = up (diffs n g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => exact ih (delta g)

/-- Test the coefficients of the signed product of a + m(c-a). -/
def mass : {d : Nat} → Expansion R d → (Nat → R) → R
  | _, .leaf w, g => w * g 0
  | _, .plus l r, g => mass l g + mass r g
  | _, .edge a c p, g => a * mass p g + (c-a) * mass p (up g)

/-- Test the coefficients of the product of a + t c (raw L insertions). -/
def saturation : {d : Nat} → Expansion R d → (Nat → R) → R
  | _, .leaf w, g => w * g 0
  | _, .plus l r, g => saturation l g + saturation r g
  | _, .edge a c p, g => a * saturation p g + c * saturation p (up g)

variable {d : Nat} (L : Laws R)
omit [OfNat R 1] [Sub R] [OfNat R 0] in
theorem sat_bound (v : Expansion R d) (s t : Nat → R)
    (h : ∀ i, i ≤ d → s i = t i) : saturation v s = saturation v t := by
  induction v generalizing s t with
  | leaf w => exact congrArg (w * ·) (h 0 (Nat.le_refl 0))
  | plus l r hl hr => rw [saturation, saturation, hl s t h, hr s t h]
  | edge a c v hv =>
    rw [saturation, saturation, hv s t (fun i hi => h i (by omega)),
        hv (up s) (up t) (fun i hi => h (i+1) (by omega))]

include L

omit [OfNat R 1] in
theorem mass_delta (p : Expansion R d) (g : Nat → R) :
    mass p (delta g) = mass p g - mass p (up g) := by
  induction p generalizing g with
  | leaf w => exact L.mul_sub w _ _
  | plus l r hl hr => rw [mass, hl, hr, L.swap, mass, mass]
  | edge a c p ih =>
    rw [mass, ih, show up (delta g) = delta (up g) from rfl, ih,
        L.mul_sub, L.mul_sub, L.swap, mass, mass]

omit [OfNat R 1] in
/-- All orders, no inverse. The j-th saturation coefficient is tested at
the j-th entry of the (d-j)-th finite difference of g. -/
theorem mass_transform (p : Expansion R d) (g : Nat → R) :
    mass p g = saturation p (fun j => diffs (d-j) g j) := by
  induction p generalizing g with
  | leaf w => rfl
  | plus l r hl hr => rw [mass, hl, hr, saturation]
  | @edge n a c p ih =>
    rw [mass, L.sub_mul, L.move, ← L.mul_sub, ← mass_delta L,
        ih (delta g), ih (up g), saturation]
    congr 2
    · apply sat_bound
      intro j hj
      rw [show n+1-j=n-j+1 by omega, diffs]
    · apply sat_bound
      intro j _
      simp only [up_diffs, up, Nat.succ_sub_succ_eq_sub]

def unitAt (k i : Nat) : R := if i = k then 1 else 0

def copies : Nat → R → R
  | 0, _ => 0
  | n+1, x => copies n x + x

theorem delta_zero_test (n : Nat) :
    diffs n (unitAt (R:=R) 0) = unitAt 0 := by
  have h : delta (unitAt (R:=R) 0) = unitAt 0 := by
    funext j
    simp [delta, unitAt, L.sub_zero]
  induction n with
  | zero => rfl
  | succ n ih => rw [diffs, h, ih]

theorem zero_test (p : Expansion R d) :
    mass p (unitAt 0) = saturation p (unitAt 0) := by
  rw [mass_transform L]
  simp only [delta_zero_test L]

omit [Add R] [Mul R] [OfNat R 0] [OfNat R 1] L in
theorem diffs_succ (n : Nat) (g : Nat → R) :
    diffs (n+1) g = delta (diffs n g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => exact ih (delta g)

theorem first_test_weights (n j : Nat) :
    diffs (n-j) (unitAt (R:=R) 1) j + copies n (unitAt 0 j) = unitAt 1 j := by
  have z (k : Nat) : copies k (0:R) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [copies, ih, L.zero_add]
  have e (k i : Nat) : diffs k (unitAt (R:=R) 1) (i+1) = unitAt 1 (i+1) := by
    change up (diffs k (unitAt (R:=R) 1)) i = _
    rw [← up_diffs, show up (unitAt (R:=R) 1) = unitAt 0 by
          funext t; simp [up, unitAt], delta_zero_test L]
    simp [unitAt]
  cases j with
  | succ i => rw [e, show (unitAt 0 (i+1) : R) = 0 by simp [unitAt], z, L.add_zero]
  | zero =>
    simp only [Nat.sub_zero]
    have first (k : Nat) : diffs k (unitAt (R:=R) 1) 0 = unitAt 1 0 - copies k (unitAt 0 0) := by
      induction k with
      | zero => rw [diffs, copies, L.sub_zero]
      | succ k ih =>
        rw [diffs_succ, delta, ih, e k 0, L.sub_add, copies]
        rfl
    rw [first, L.sub_cancel]

omit [OfNat R 1] in
theorem sat_add (p : Expansion R d) (g h : Nat → R) :
    saturation p (fun i => g i + h i) = saturation p g + saturation p h := by
  have interchange (x y z w : R) : (x+y)+(z+w) = (x+z)+(y+w) := by
    rw [← L.assoc, L.assoc y, L.commute y z, ← L.assoc, L.assoc]
  induction p generalizing g h with
  | leaf w => exact L.mul_add w _ _
  | plus l r hl hr => rw [saturation, hl, hr, interchange, saturation, saturation]
  | edge a c p ih =>
    rw [saturation, ih g h, show up (fun i => g i + h i) = fun i => up g i + up h i from rfl,
        ih, L.mul_add, L.mul_add, interchange, saturation, saturation]

omit [OfNat R 1] in
theorem sat_copies (p : Expansion R d) (n : Nat) (g : Nat → R) :
    saturation p (fun j => copies n (g j)) = copies n (saturation p g) := by
  induction n with
  | zero =>
    simp only [copies]
    induction p with
    | leaf w => exact L.mul_zero w
    | plus l r hl hr => rw [saturation, hl, hr, L.add_zero]
    | edge a c p ih =>
      rw [saturation, show up (fun _ => (0:R)) = fun _ => 0 from rfl, ih, L.mul_zero, L.mul_zero, L.add_zero]
  | succ n ih => simp only [copies]; rw [sat_add L, ih]

/-- [m]F + d [1]F = [t]G. The d contact counts the *unfilled* pairs. -/
theorem first_test (p : Expansion R d) :
    mass p (unitAt 1) + copies d (mass p (unitAt 0)) = saturation p (unitAt 1) := by
  rw [zero_test L, mass_transform L, ← sat_copies L, ← sat_add L]
  exact congrArg (saturation p) (funext (first_test_weights L d))

theorem odd_vacuum (p : Expansion R d) (h : mass p (unitAt 0) = 0) :
    mass p (unitAt 1) = saturation p (unitAt 1) := by
  have z (n : Nat) : copies n (0:R) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [copies, ih, L.add_zero]
  have step := first_test L p
  rw [h, z, L.add_zero] at step
  exact step
end Majorana1655

namespace Majorana1655

variable {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 0] [OfNat R 1]

omit [Add R] [Mul R] in
theorem weights_above (sub0 : ∀ x : R, x - 0 = x)
    (k j n : Nat) (hj : k ≤ j) :
    diffs n (unitAt (R:=R) k) j = unitAt k j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [diffs_succ, delta, ih j hj, ih (j+1) (by omega),
      show unitAt (R:=R) k (j+1) = 0 from if_neg (by omega), sub0]

variable {d : Nat} (L : Laws R)
include L
/-- If all raw powers below r miss the kernel, the first r+1 coefficients
    of the physical deformation and of the raw insertion agree. -/
theorem below_threshold (p : Expansion R d) (r : Nat)
    (kill : ∀ g : Nat → R, (∀ j, r ≤ j → g j = 0) → saturation p g = 0)
    (k : Nat) (h : k ≤ r) :
    mass p (unitAt k) = saturation p (unitAt k) := by
  let v := unitAt (R:=R) k
  let w := fun j => diffs (d-j) v j
  let b := fun j => w j - v j
  have eq : w = fun j => b j + v j := funext fun j => (L.sub_cancel (w j) (v j)).symm
  have van : saturation p b = 0 := by
    apply kill b
    intro j hj
    unfold b w v
    rw [weights_above L.sub_zero k j _ (Nat.le_trans h hj)]
    have hy := L.move (v j) 0 (v j)
    rw [L.add_zero] at hy
    exact hy.symm.trans ((L.commute _ _).trans (L.sub_cancel _ _))
  rw [mass_transform L]
  change saturation p w = _
  rw [eq, sat_add L, van, L.zero_add]

end Majorana1655
