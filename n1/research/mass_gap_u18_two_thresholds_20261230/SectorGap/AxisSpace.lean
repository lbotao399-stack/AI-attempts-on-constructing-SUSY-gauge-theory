import SectorGap.AxisEntry
import SectorGap.AxisCycle

/-!
# The spatial block has one diagonal coefficient

A half turn separates the first two spatial components from scalars,
the time component and the third direction. Cycling the axes gives the
remaining separations, in both orders, and identifies the three diagonal
entries. No assumption on parity of a vector is needed here.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open LatticeDag.Xi LatticeDag.Charges

variable {T : Theory} {K : Ker T.L} {d : ℝ}

def Silent {L : Type} [AddCommGroup L] [Module ℂ L] (K : Ker L)
    (d : ℝ) (X Y : L) := entry K d X Y = 0 ∧ entry K d Y X = 0

theorem half_zero (cl : Clauses T K) (hd : 0 < d) {X Y : T.L}
    (hx : T.rot (halfA,halfB) X = X) (hy : T.rot (halfA,halfB) Y = -Y) :
    Silent K d X Y := by
  have a := rotate cl hd half_still X Y
  have b := rotate cl hd half_still Y X
  rw [hx,hy,neg_right] at a
  rw [hx,hy,neg_left] at b
  exact ⟨by linear_combination -a / 2, by linear_combination -b / 2⟩

theorem carry (cl : Clauses T K) (hd : 0 < d) {X Y X' Y' : T.L}
    (hx : T.rot (cycleA,cycleB) X = X') (hy : T.rot (cycleA,cycleB) Y = Y') :
    Silent K d X' Y' ↔ Silent K d X Y := by
  rw [← hx,← hy,Silent,Silent,rotate cl hd cycle_still,rotate cl hd cycle_still]

theorem space_zero (cl : Clauses T K) (hd : 0 < d) (c : ChiralLabelsT T)
    {X : T.L} (hx : T.rot (halfA,halfB) X = X) (hx' : T.rot (cycleA,cycleB) X = X) :
    Silent K d X (T.R 1) ∧ Silent K d X (T.R 2) ∧ Silent K d X (T.R 3) := by
  have z : Silent K d X (T.R 1) := half_zero cl hd hx (half_vec c 1)
  exact ⟨z,half_zero cl hd hx (half_vec c 2),(carry cl hd hx' (cycle_vec c 1)).2 z⟩

theorem separate (cl : Clauses T K) (hd : 0 < d) (c : ChiralLabelsT T) :
    Silent K d (T.R 1) (T.R 2) ∧ Silent K d (T.R 3) (T.R 1) ∧
    Silent K d (T.R 3) (T.R 2) := by
  have z : Silent K d (T.R 3) (T.R 1) := half_zero cl hd (half_vec c 3) (half_vec c 1)
  exact ⟨(carry cl hd (cycle_vec c 1) (cycle_vec c 2)).1 z,z,
    half_zero cl hd (half_vec c 3) (half_vec c 2)⟩

theorem isotropic (cl : Clauses T K) (hd : 0 < d) (c : ChiralLabelsT T) :
    entry K d (T.R 2) (T.R 2) = entry K d (T.R 1) (T.R 1) ∧
    entry K d (T.R 3) (T.R 3) = entry K d (T.R 1) (T.R 1) := by
  have a := rotate cl hd cycle_still (T.R 1) (T.R 1)
  have b := rotate cl hd cycle_still (T.R 2) (T.R 2)
  rw [cycle_vec c] at a b
  exact ⟨b.symm,a⟩

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.half_zero
#print axioms SectorGap.AxisTest.carry
#print axioms SectorGap.AxisTest.space_zero
#print axioms SectorGap.AxisTest.separate
#print axioms SectorGap.AxisTest.isotropic
