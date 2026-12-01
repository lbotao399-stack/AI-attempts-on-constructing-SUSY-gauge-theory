import Std

namespace Wilson.CurvatureProbe

/- A signed pair represents its first entry minus its second in a ring.
   The two product parts below are the positive and negative terms of
   the product of two such differences. -/
def wedgePair {R : Type} [Mul R] (pi pj vi vj : R) : R × R :=
  (pi * vj, pj * vi)

def positivePart {R : Type} [Add R] [Mul R] (x y : R × R) : R :=
  x.1 * y.1 + x.2 * y.2

def negativePart {R : Type} [Add R] [Mul R] (x y : R × R) : R :=
  x.1 * y.2 + x.2 * y.1

/-- The signed Plücker polynomial has identical positive and negative
    parts. This division-free identity holds in any commutative semiring.
    Only associativity and commutativity are needed after expansion. -/
theorem pluckerBalanced {R : Type} [Add R] [Mul R]
    [Std.Associative (α := R) (· + ·)] [Std.Commutative (α := R) (· + ·)]
    [Std.Associative (α := R) (· * ·)] [Std.Commutative (α := R) (· * ·)]
    (p0 p1 p2 p3 v0 v1 v2 v3 : R) :
    let q01 := wedgePair p0 p1 v0 v1
    let q02 := wedgePair p0 p2 v0 v2
    let q03 := wedgePair p0 p3 v0 v3
    let q12 := wedgePair p1 p2 v1 v2
    let q13 := wedgePair p1 p3 v1 v3
    let q23 := wedgePair p2 p3 v2 v3
    positivePart q01 q23 + negativePart q02 q13 + positivePart q03 q12 =
      negativePart q01 q23 + positivePart q02 q13 + negativePart q03 q12 := by
  dsimp [wedgePair, positivePart, negativePart]
  ac_rfl

def minor (pi pj vi vj : Int) : Int := pi * vj - pj * vi

theorem plucker (p0 p1 p2 p3 v0 v1 v2 v3 : Int) :
    minor p0 p1 v0 v1 * minor p2 p3 v2 v3 -
    minor p0 p2 v0 v2 * minor p1 p3 v1 v3 +
    minor p0 p3 v0 v3 * minor p1 p2 v1 v2 = 0 := by
  simp only [minor, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

/-- Entries use the upper triangular order on planes 01,02,03,12,13,23. -/
def curvatureValue (t : Fin 21 → Int) (p v : Vec4) : Int :=
  let q01 := minor p.x0 p.x1 v.x0 v.x1
  let q02 := minor p.x0 p.x2 v.x0 v.x2
  let q03 := minor p.x0 p.x3 v.x0 v.x3
  let q12 := minor p.x1 p.x2 v.x1 v.x2
  let q13 := minor p.x1 p.x3 v.x1 v.x3
  let q23 := minor p.x2 p.x3 v.x2 v.x3
  t 0 * q01 * q01 +
  2 * t 1 * q01 * q02 +
  2 * t 2 * q01 * q03 +
  2 * t 3 * q01 * q12 +
  2 * t 4 * q01 * q13 +
  2 * t 5 * q01 * q23 +
  t 6 * q02 * q02 +
  2 * t 7 * q02 * q03 +
  2 * t 8 * q02 * q12 +
  2 * t 9 * q02 * q13 +
  2 * t 10 * q02 * q23 +
  t 11 * q03 * q03 +
  2 * t 12 * q03 * q12 +
  2 * t 13 * q03 * q13 +
  2 * t 14 * q03 * q23 +
  t 15 * q12 * q12 +
  2 * t 16 * q12 * q13 +
  2 * t 17 * q12 * q23 +
  t 18 * q13 * q13 +
  2 * t 19 * q13 * q23 +
  t 20 * q23 * q23

def vanishesOnProbes (t : Fin 21 → Int) : Prop :=
  curvatureValue t ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ = 0 ∧
  curvatureValue t ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 0 ∧
  curvatureValue t ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 0 ∧
  curvatureValue t ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨1, 0, 0, 0⟩ ⟨0, 1, 1, 0⟩ = 0 ∧
  curvatureValue t ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨0, 1, 0, 0⟩ ⟨-1, 0, 1, 0⟩ = 0 ∧
  curvatureValue t ⟨0, 1, 0, 0⟩ ⟨-1, 0, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 1⟩ = 0 ∧
  curvatureValue t ⟨0, 0, 1, 0⟩ ⟨-1, -1, 0, 0⟩ = 0 ∧
  curvatureValue t ⟨0, 0, 1, 0⟩ ⟨-1, 0, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨0, 0, 0, 1⟩ ⟨-1, -1, 0, 0⟩ = 0 ∧
  curvatureValue t ⟨0, 0, 0, 1⟩ ⟨-1, 0, -1, 0⟩ = 0 ∧
  curvatureValue t ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩ = 0 ∧
  curvatureValue t ⟨0, 0, 1, 0⟩ ⟨0, -1, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨0, 0, 0, 1⟩ ⟨0, -1, -1, 0⟩ = 0 ∧
  curvatureValue t ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, 1⟩ = 0 ∧
  curvatureValue t ⟨1, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩ = 0

/-- The only possible nonzero coordinates are (01,23), (02,13), (03,12).
    In these coordinates the kernel is the integer span of (1,-1,1). -/
def pluckerLine (t : Fin 21 → Int) : Prop :=
  t 0 = 0 ∧
  t 1 = 0 ∧
  t 2 = 0 ∧
  t 3 = 0 ∧
  t 4 = 0 ∧
  t 6 = 0 ∧
  t 7 = 0 ∧
  t 8 = 0 ∧
  t 10 = 0 ∧
  t 11 = 0 ∧
  t 13 = 0 ∧
  t 14 = 0 ∧
  t 15 = 0 ∧
  t 16 = 0 ∧
  t 17 = 0 ∧
  t 18 = 0 ∧
  t 19 = 0 ∧
  t 20 = 0 ∧
  t 5 = t 12 ∧ t 9 = -(t 12)

set_option maxHeartbeats 1800000 in
theorem probeKernel (t : Fin 21 → Int) : vanishesOnProbes t ↔ pluckerLine t := by
  simp [vanishesOnProbes, curvatureValue, minor, pluckerLine]
  omega

#print axioms pluckerBalanced
#print axioms plucker
#print axioms probeKernel

end Wilson.CurvatureProbe
