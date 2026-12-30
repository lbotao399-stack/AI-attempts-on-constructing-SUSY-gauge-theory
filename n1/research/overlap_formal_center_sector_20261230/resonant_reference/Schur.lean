import Std

/-!
A finite Schur calculation for one resonant pair, Issue 1655.
The two summands on each side may be different spaces. The pivot
must have an actual two-sided inverse. No gap or existence of an
invertible chart is inferred here. All products of maps below have
a specified order. Only addition of vectors is commutative.
-/
namespace Resonant

class Space (X : Type) extends Zero X, Add X, Sub X where
  assoc (a b c : X) : (a + b) + c = a + (b + c)
  comm (a b : X) : a + b = b + a
  az (a : X) : a + 0 = a
  undo (a b : X) : (a - b) + b = a
  cancel (a b : X) : (a + b) - b = a

variable {X Y U V : Type} [Space X] [Space Y] [Space U] [Space V]

theorem Space.za (a : X) : 0 + a = a := (Space.comm _ _).trans (Space.az _)
theorem Space.sz (a : X) : a - 0 = a := by
  have h := Space.cancel a 0
  rwa [Space.az] at h

theorem Space.move (a b c : X) : a + (b - c) = (a - c) + b := by
  have aux (x y : X) : x + (y - c) = (x + y) - c := by
    conv => rhs; arg 1; arg 2; rw [← Space.undo y c]
    rw [← Space.assoc, Space.cancel]
  rw [aux, Space.comm (a - c), aux, Space.comm b a]

structure Hom (A B : Type) [Space A] [Space B] where
  run : A → B
  map_zero : run 0 = 0
  map_add : ∀ x y, run (x + y) = run x + run y

instance : CoeFun (Hom X Y) (fun _ => X → Y) := ⟨Hom.run⟩

theorem Hom.map_sub (f : Hom X Y) (a b : X) : f (a - b) = f a - f b := by
  conv => rhs; arg 1; arg 2; rw [← Space.undo a b]
  rw [f.map_add, Space.cancel]

/-- On the complementary summand, inverse is an explicit map. -/
def TwoSided {A B : Type} (f : A → B) (g : B → A) : Prop :=
  (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y

structure Block (X Y U V : Type) [Space X] [Space Y] [Space U] [Space V] where
  A : Hom X U
  B : Hom Y U
  C : Hom X V
  D : Hom Y V

namespace Block

variable (M : Block X Y U V) (T : Hom V Y)

def act (p : X × Y) : U × V := (M.A p.1 + M.B p.2, M.C p.1 + M.D p.2)
def schur (x : X) : U := M.A x - M.B (T (M.C x))
def right (p : X × Y) : X × Y := (p.1, p.2 - T (M.C p.1))
def rightInv (p : X × Y) : X × Y := (p.1, p.2 + T (M.C p.1))
def left (q : U × V) : U × V := (q.1 - M.B (T q.2), q.2)
def leftInv (q : U × V) : U × V := (q.1 + M.B (T q.2), q.2)
def diagonal (p : X × Y) : U × V := (M.schur T p.1, M.D p.2)

theorem triangular_right : TwoSided (M.right T) (M.rightInv T) := by
  constructor <;> intro p <;> simp [right, rightInv, Space.undo, Space.cancel]

theorem triangular_left : TwoSided (M.left T) (M.leftInv T) := by
  constructor <;> intro p <;> simp [left, leftInv, Space.undo, Space.cancel]

variable (pivot : TwoSided M.D T)
include pivot

/-- L M R = diag(A − B T C, D) where T = D⁻¹. -/
theorem schur_reduce (p : X × Y) :
    M.left T (M.act (M.right T p)) = M.diagonal T p := by
  have e : M.C p.1 + M.D (p.2 - T (M.C p.1)) = M.D p.2 := by
    rw [Hom.map_sub, pivot.2, Space.comm, Space.undo]
  simp only [act, left, right, diagonal, schur, e, pivot.1]
  rw [Hom.map_sub, Space.move, Space.cancel]

theorem schur_reconstruct (p : X × Y) :
    M.leftInv T (M.diagonal T (M.rightInv T p)) = M.act p := by
  rw [← M.schur_reduce T pivot, (M.triangular_left T).1, (M.triangular_right T).2]

/-- A solution with prescribed output has exactly one complementary coordinate
for each solution of the reduced inhomogeneous equation. -/
theorem solve_iff (x : X) (y : Y) (u : U) (v : V) :
    M.act (x,y) = (u,v) ↔ M.schur T x = u - M.B (T v) ∧ y = T v - T (M.C x) := by
  have e : M.left T (M.act (x,y)) = (M.schur T x, M.D (y + T (M.C x))) := by
    rw [← M.schur_reconstruct T pivot, (M.triangular_left T).2]
    rfl
  constructor
  · intro h
    rw [h] at e
    obtain ⟨a,b⟩ := Prod.mk.inj e.symm
    have h' := congrArg T.run b
    rw [pivot.1] at h'
    exact ⟨a, by rw [← h', Space.cancel]⟩
  · rintro ⟨a, rfl⟩
    rw [← M.schur_reconstruct T pivot]
    simp only [leftInv, rightInv, diagonal, Space.undo, pivot.2, a]

theorem kernel_iff (x : X) (y : Y) :
    M.act (x,y) = (0,0) ↔ M.schur T x = 0 ∧ y = 0 - T (M.C x) := by
  rw [M.solve_iff T pivot, T.map_zero, M.B.map_zero, Space.sz]

/-- R diag(H,T) L. The reduced inverse H need only be two-sided. -/
def liftInverse (H : U → X) (q : U × V) : X × Y :=
  let w := M.left T q
  M.right T (H w.1, T w.2)

theorem lift_inverse (H : U → X) (h : TwoSided (M.schur T) H) :
    TwoSided M.act (M.liftInverse T H) := by
  constructor
  · intro p
    unfold liftInverse
    rw [← M.schur_reconstruct T pivot, (M.triangular_left T).2]
    simp only [diagonal, h.1, pivot.1, (M.triangular_right T).2]
  · intro q
    have e : M.left T (M.act (M.liftInverse T H q)) = M.left T q := by
      unfold liftInverse
      rw [M.schur_reduce T pivot]
      simp only [diagonal, h.2, pivot.2]
    simpa only [(M.triangular_left T).1] using congrArg (M.leftInv T) e

theorem restrict_inverse (G : U × V → X × Y) (h : TwoSided M.act G) :
    TwoSided (M.schur T) (fun u => (G (u,0)).1) := by
  constructor
  · intro x
    have e := (M.solve_iff T pivot x (0 - T (M.C x)) (M.schur T x) 0).mpr
      (by simp only [T.map_zero, M.B.map_zero, Space.sz, and_self])
    dsimp only
    rw [← e, h.1]
  · intro u
    have e := (M.solve_iff T pivot (G (u,0)).1 (G (u,0)).2 u 0).mp (h.2 _)
    simpa only [T.map_zero, M.B.map_zero, Space.sz] using e.1

theorem invertible_iff :
    (∃ G, TwoSided M.act G) ↔ ∃ H, TwoSided (M.schur T) H := by
  constructor
  · rintro ⟨G,h⟩
    exact ⟨_, M.restrict_inverse T pivot G h⟩
  · rintro ⟨H,h⟩
    exact ⟨_, M.lift_inverse T pivot H h⟩

/-- Antilinearity requires no complex-linear hypothesis here. Each J need
only respect addition. Commutation with the pivot inverse is derived. -/
theorem schur_intertwines (jx : Hom X X) (jy : Hom Y Y) (ju : Hom U U) (jv : Hom V V)
    (a : ∀ x, M.A (jx x) = ju (M.A x)) (b : ∀ y, M.B (jy y) = ju (M.B y))
    (c : ∀ x, M.C (jx x) = jv (M.C x)) (d : ∀ y, M.D (jy y) = jv (M.D y))
    (x : X) : M.schur T (jx x) = ju (M.schur T x) := by
  have invJ (v : V) : T (jv v) = jy (T v) := by
    have e := congrArg T.run (d (T v))
    rw [pivot.1, pivot.2] at e
    exact e.symm
  rw [schur, a, c, invJ, b, schur, Hom.map_sub]

end Block

/-!
Real coordinates for the complex two-column calculation. We use just
the displayed scalar laws, e.g. on the reals. The cone is the nonnegative
cone. No matrix or quaternion identity is a class field.
-/
class Coord (R : Type) extends Zero R, Add R, Neg R, Mul R where
  add_comm (x y : R) : x + y = y + x
  add_zero (x : R) : x + 0 = x
  add_neg (x : R) : x + -x = 0
  neg_neg (x : R) : - -x = x
  neg_add (x y : R) : -(x + y) = -x + -y
  neg_zero : -(0 : R) = 0
  mul_comm (x y : R) : x * y = y * x
  mul_neg (x y : R) : x * -y = -(x * y)
  mul_zero (x : R) : x * 0 = 0
  nn : R → Prop
  sq_nn (x : R) : nn (x * x)
  add_nn {x y : R} : nn x → nn y → nn (x + y)
  add_eq_zero {x y : R} : nn x → nn y → x + y = 0 → x = 0 ∧ y = 0
  sq_eq_zero {x : R} : x * x = 0 → x = 0

/-- An exact instance requiring no field division. -/
instance integerCoordinates : Coord Int where
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  neg_neg := Int.neg_neg
  neg_add := fun _ _ => Int.neg_add
  neg_zero := Int.neg_zero
  mul_comm := Int.mul_comm
  mul_neg := Int.mul_neg
  mul_zero := Int.mul_zero
  nn x := 0 ≤ x
  sq_nn x := by
    rcases Int.le_total 0 x with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  add_nn := Int.add_nonneg
  add_eq_zero := by intros; omega
  sq_eq_zero h := (Int.mul_eq_zero.mp h).elim id id

variable {R : Type} [Coord R]

theorem Coord.neg_mul (a b : R) : -a * b = -(a * b) := by
  rw [Coord.mul_comm, Coord.mul_neg, Coord.mul_comm b a]

structure Complex (R : Type) where
  re : R
  im : R

namespace Complex

def real (a : R) : Complex R := ⟨a,0⟩
def conj (z : Complex R) : Complex R := ⟨z.re, -z.im⟩
def sq (z : Complex R) : R := z.re * z.re + z.im * z.im

instance : Zero (Complex R) := ⟨real 0⟩
instance : Add (Complex R) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Complex R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Mul (Complex R) := ⟨fun z w =>
  ⟨z.re * w.re + -(z.im * w.im), z.re * w.im + z.im * w.re⟩⟩

theorem real_zero : real (0 : R) = 0 := rfl
theorem zero_re : (0 : Complex R).re = 0 := rfl
theorem neg_zero : -(0 : Complex R) = 0 := by
  change Complex.mk (-(0 : R)) (-0) = ⟨0,0⟩
  rw [Coord.neg_zero]

theorem conj_zero : conj (0 : Complex R) = 0 := by
  change Complex.mk (0 : R) (-0) = ⟨0,0⟩
  rw [Coord.neg_zero]

theorem real_add (x y : R) : real x + real y = real (x + y) := by
  change Complex.mk (x + y) (0 + 0) = ⟨x + y,0⟩
  rw [Coord.add_zero]

theorem conj_conj (z : Complex R) : conj (conj z) = z := by
  simp only [conj, Coord.neg_neg]

theorem conj_neg (z : Complex R) : conj (-z) = -conj z := rfl

theorem neg_neg (z : Complex R) : - -z = z := by
  change Complex.mk (- -z.re) (- -z.im) = z
  simp only [Coord.neg_neg]

theorem add_neg (z : Complex R) : z + -z = 0 := by
  change Complex.mk (z.re + -z.re) (z.im + -z.im) = ⟨0,0⟩
  rw [Coord.add_neg, Coord.add_neg]

theorem add_comm (z w : Complex R) : z + w = w + z := by
  change Complex.mk (z.re + w.re) (z.im + w.im) = ⟨w.re + z.re,w.im + z.im⟩
  rw [Coord.add_comm z.re, Coord.add_comm z.im]

theorem mul_comm (z w : Complex R) : z * w = w * z := by
  change Complex.mk (z.re * w.re + -(z.im * w.im)) (z.re * w.im + z.im * w.re) =
    ⟨w.re * z.re + -(w.im * z.im), w.re * z.im + w.im * z.re⟩
  rw [Coord.mul_comm z.re w.re, Coord.mul_comm z.im w.im,
    Coord.mul_comm z.re w.im, Coord.mul_comm z.im w.re, Coord.add_comm (w.im * z.re)]

theorem mul_neg (z w : Complex R) : z * -w = -(z * w) := by
  change Complex.mk (z.re * -w.re + -(z.im * -w.im)) (z.re * -w.im + z.im * -w.re) =
    ⟨-(z.re * w.re + -(z.im * w.im)), -(z.re * w.im + z.im * w.re)⟩
  simp only [Coord.mul_neg, Coord.neg_add]

theorem neg_mul (z w : Complex R) : -z * w = -(z * w) := by
  rw [mul_comm, mul_neg, mul_comm w z]

theorem mul_conj (z : Complex R) : z * conj z = real z.sq := by
  change Complex.mk (z.re * z.re + -(z.im * -z.im)) (z.re * -z.im + z.im * z.re) =
    ⟨z.re * z.re + z.im * z.im, 0⟩
  rw [Coord.mul_neg, Coord.neg_neg, Coord.mul_neg, Coord.mul_comm z.im z.re,
    Coord.add_comm (-(z.re * z.im)), Coord.add_neg]

theorem conj_mul (z : Complex R) : conj z * z = real z.sq :=
  (mul_comm _ _).trans (mul_conj z)

theorem sq_nn (z : Complex R) : Coord.nn z.sq :=
  Coord.add_nn (Coord.sq_nn _) (Coord.sq_nn _)

theorem sq_zero_iff (z : Complex R) : z.sq = 0 ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨hr,hi⟩ := Coord.add_eq_zero (Coord.sq_nn _) (Coord.sq_nn _) h
    cases z
    · exact (congrArg (fun x => Complex.mk x _) (Coord.sq_eq_zero hr)).trans (congrArg (Complex.mk 0) (Coord.sq_eq_zero hi))
  · rintro rfl
    change (0 : R) * 0 + 0 * 0 = 0
    rw [Coord.mul_zero, Coord.add_zero]

end Complex

/-- Complex coefficients in one ordered paired basis (e, J e). -/
structure Spin (R : Type) where
  a : Complex R
  b : Complex R

namespace Spin

instance : Zero (Spin R) := ⟨⟨0,0⟩⟩
instance : Neg (Spin R) := ⟨fun z => ⟨-z.a,-z.b⟩⟩

def J (v : Spin R) : Spin R := ⟨-v.b.conj, v.a.conj⟩
def normSq (v : Spin R) : R := v.a.sq + v.b.sq

theorem J_sq (v : Spin R) : J (J v) = -v := by
  simp only [J, Complex.conj_conj, Complex.conj_neg]
  rfl

theorem J_zero : J (0 : Spin R) = 0 := by
  change Spin.mk (-Complex.conj (0 : Complex R)) (Complex.conj 0) = ⟨0,0⟩
  rw [Complex.conj_zero, Complex.neg_zero]

theorem normSq_nn (v : Spin R) : Coord.nn v.normSq :=
  Coord.add_nn v.a.sq_nn v.b.sq_nn

theorem normSq_zero_iff (v : Spin R) : v.normSq = 0 ↔ v = 0 := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := Coord.add_eq_zero v.a.sq_nn v.b.sq_nn h
    rw [Complex.sq_zero_iff] at ha hb
    exact (congrArg (fun x => Spin.mk x _) ha).trans (congrArg (Spin.mk 0) hb)
  · rintro rfl
    change Complex.sq (0 : Complex R) + Complex.sq 0 = 0
    rw [(Complex.sq_zero_iff _).mpr rfl, Coord.add_zero]

end Spin

/-- Two columns of a complex 2 by 2 matrix, stored in that order. -/
structure Mat (R : Type) where
  col₁ : Spin R
  col₂ : Spin R

namespace Mat

instance : Zero (Mat R) := ⟨⟨0,0⟩⟩

def paired (v : Spin R) : Mat R := ⟨v, v.J⟩
def scalar (d : R) : Mat R := ⟨⟨Complex.real d,0⟩, ⟨0,Complex.real d⟩⟩

def det (Q : Mat R) : Complex R := Q.col₁.a * Q.col₂.b + -(Q.col₂.a * Q.col₁.b)
def adj (Q : Mat R) : Mat R :=
  ⟨⟨Q.col₁.a.conj, Q.col₂.a.conj⟩, ⟨Q.col₁.b.conj, Q.col₂.b.conj⟩⟩
def mv (Q : Mat R) (x : Spin R) : Spin R :=
  ⟨Q.col₁.a * x.a + Q.col₂.a * x.b, Q.col₁.b * x.a + Q.col₂.b * x.b⟩
def mul (P Q : Mat R) : Mat R := ⟨P.mv Q.col₁, P.mv Q.col₂⟩

theorem paired_det (v : Spin R) : (paired v).det = Complex.real v.normSq := by
  simp only [det, paired, Spin.J, Spin.normSq, Complex.neg_mul, Complex.neg_neg,
    Complex.conj_mul, Complex.mul_conj, Complex.real_add]

theorem paired_det_nn (v : Spin R) : Coord.nn (paired v).det.re := by
  rw [paired_det]
  exact v.normSq_nn

theorem paired_det_zero_iff (v : Spin R) : (paired v).det = 0 ↔ paired v = 0 := by
  constructor
  · intro h
    rw [paired_det] at h
    have hz := v.normSq_zero_iff.mp (congrArg Complex.re h)
    rw [hz, paired, Spin.J_zero]
    rfl
  · intro h
    have hz : v = 0 := congrArg Mat.col₁ h
    rw [paired_det, v.normSq_zero_iff.mpr hz]
    rfl

theorem paired_adjoint (v : Spin R) : (paired v).adj = paired ⟨v.a.conj,-v.b⟩ := by
  simp only [paired, adj, Spin.J, Complex.conj_neg, Complex.conj_conj, Complex.neg_neg]

/-- Division-free left inverse formula with the exact scalar denominator. -/
theorem gram (v : Spin R) :
    (paired v).adj.mul (paired v) = scalar v.normSq := by
  rw [paired_adjoint]
  simp only [mul, mv, paired, Spin.J, scalar, Spin.normSq, Complex.conj_neg,
    Complex.conj_conj, Complex.neg_neg, Complex.neg_mul, Complex.mul_neg,
    Complex.conj_mul, Complex.mul_conj, Complex.real_add]
  rw [Coord.add_comm v.b.sq, Complex.mul_comm v.b v.a,
      Complex.mul_comm v.a.conj v.b.conj, Complex.add_comm (-(v.a * v.b)),
      Complex.add_neg, Complex.add_comm (-(v.b.conj * v.a.conj)), Complex.add_neg]

/-- Division-free right inverse formula with the same denominator. -/
theorem cogram (v : Spin R) :
    (paired v).mul (paired v).adj = scalar v.normSq := by
  rw [paired_adjoint]
  simp only [mul, mv, paired, Spin.J, scalar, Spin.normSq, Complex.conj_neg,
    Complex.conj_conj, Complex.neg_neg, Complex.neg_mul, Complex.mul_neg,
    Complex.conj_mul, Complex.mul_conj, Complex.real_add]
  rw [Coord.add_comm v.b.sq, Complex.mul_comm v.b v.a.conj,
      Complex.mul_comm v.a v.b.conj, Complex.add_neg, Complex.add_neg]

end Mat

/-- Columns of the Schur map in the specified frames. In the intended
application the input and output spaces X,U are complex two-dimensional
and e, jx e give the paired input basis. The result only uses the frame
identity and the four block intertwining relations. -/
def Block.columns (M : Block X Y U V) (T : Hom V Y) (jx : Hom X X)
    (frame : U → Spin R) (e : X) : Mat R :=
  ⟨frame (M.schur T e), frame (M.schur T (jx e))⟩

theorem Block.resonant_pair (M : Block X Y U V) (T : Hom V Y)
    (pivot : TwoSided M.D T)
    (jx : Hom X X) (jy : Hom Y Y) (ju : Hom U U) (jv : Hom V V)
    (a : ∀ x, M.A (jx x) = ju (M.A x)) (b : ∀ y, M.B (jy y) = ju (M.B y))
    (c : ∀ x, M.C (jx x) = jv (M.C x)) (d : ∀ y, M.D (jy y) = jv (M.D y))
    (frame : U → Spin R) (hf : ∀ u, frame (ju u) = (frame u).J) (e : X) :
    let Q := M.columns T jx frame e
    let w := frame (M.schur T e)
    Q = Mat.paired w ∧
    Q.det = Complex.real w.normSq ∧ Coord.nn Q.det.re ∧
    (Q.det = 0 ↔ Q = 0) ∧
    Q.adj.mul Q = Mat.scalar w.normSq ∧ Q.mul Q.adj = Mat.scalar w.normSq := by
  have h : M.columns T jx frame e = Mat.paired (frame (M.schur T e)) := by
    rw [Block.columns, M.schur_intertwines T pivot jx jy ju jv a b c d, hf]
    rfl
  dsimp only
  rw [h]
  exact ⟨rfl, Mat.paired_det _, Mat.paired_det_nn _, Mat.paired_det_zero_iff _,
    Mat.gram _, Mat.cogram _⟩

/-- Exact integer checks of orientation and both nonzero components.
The singular case of the theorem above also covers w = 0. -/
example : (Mat.paired (Spin.mk (R := Int) ⟨1,2⟩ ⟨-3,4⟩)).det = Complex.real 30 := by
  rw [Mat.paired_det]
  rfl

end Resonant
