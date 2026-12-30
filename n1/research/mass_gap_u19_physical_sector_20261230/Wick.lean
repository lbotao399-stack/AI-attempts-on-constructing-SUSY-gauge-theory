import Mathlib

/-! Exact free mass-bilinear four-point coefficient at ordered Euclidean
centres, with translations along spatial direction 3. -/

namespace PhysicalSector

def grid : List (Fin 4 → ℤ) :=
  [![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
   ![1,1,0,0], ![1,0,1,0], ![1,0,0,1]]

def cube {K : Type} [Sub K] : List (Fin 4 → ℤ) → ((Fin 4 → ℤ) → K) → (Fin 4 → ℤ) → K
  | [], g, y => g y
  | a :: l, g, y => cube l g y - cube l g (y + a)

/-- Full Wick moment in units of π⁻⁸ for the four centres (j,0,0,y j).
The first two terms are the two disconnected contractions. -/
def wick (y : Fin 4 → ℤ) : ℚ :=
  let a := y 0 - y 1
  let b := y 1 - y 2
  let c := y 2 - y 3
  let d := y 3 - y 0
  let p : ℤ := (1 + a^2) * (1 + c^2)
  let q : ℤ := (1 + b^2) * (9 + d^2)
  let tr : ℤ := (1 + a*b)*(-3 + c*d) - (a-b)*(-d-3*c)
  9 / (p : ℚ)^3 + 9 / (q : ℚ)^3 - 6 * (tr : ℚ) / ((p : ℚ) * q)^2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem wick_value : cube grid wick 0 = (-10695463 / 63375000 : ℚ) := by
  decide +kernel

#print axioms PhysicalSector.grid
#print axioms PhysicalSector.cube
#print axioms PhysicalSector.wick
#print axioms PhysicalSector.wick_value
end PhysicalSector
