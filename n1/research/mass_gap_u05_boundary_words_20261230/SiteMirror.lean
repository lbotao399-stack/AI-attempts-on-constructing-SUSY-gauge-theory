import BoundaryWords.OneMark
import LatticeDag.Ordered.Mean
import PairedWords.OrderParity
import PairedWords.AveragedCoefficients

/-! The point value is linear, vanishes on odd terms and obeys the exact antilinear reflection identity on every even lattice. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {tr : Trajectory} {a β m : ℝ} {x y : Site n} {P Q : Raw}
variable {D : Notes tr} {V : Label} {z : Constants}

theorem point_sm (a β m : ℝ) (x : Site n) (c : ℂ) (P : Raw) :
    pointValue a β m x (c • P) = c * pointValue a β m x P := by
  simp only [pointValue,map_smul]
  exact expect_smul β m c (fun U => order (polyAt a U x P))

theorem point_add (a β m : ℝ) (x : Site n) (P Q : Raw) :
    pointValue a β m x (P + Q) = pointValue a β m x P + pointValue a β m x Q := by
  simp only [pointValue,map_add]
  exact expect_add β m (good_order (good_poly a x P)) (good_order (good_poly a x Q))

theorem point_odd (h : P ∈ RawPar 1) (a β m : ℝ) (x : Site n) :
    pointValue a β m x P = 0 :=
  expect_odd β m (O:=fun U => order (polyAt a U x P)) fun U => order_parity (polyAt_par h a U x)

theorem point_mirror (he : Even n) (μ : Fin 4) (a β m : ℝ) (x : Site n) (P : Raw) :
    pointValue a β m x (LatticeDag.Symmetry.refl μ P) = star (pointValue a β m x P) := by
  have g : 1 < n := by
    have t : n ≠ 0 := NeZero.ne n
    obtain ⟨k,h⟩ := he
    omega
  let z : Fin n := ⟨1,g⟩
  let y : Site n := (z,z,z,z)
  have f : rsgn μ y = 1 := by fin_cases μ <;> simp [rsgn,coord,y,z]
  rw [point_site _ _ _ x y,point_site _ _ _ x (rsite μ y)]
  unfold pointValue
  rw [← expect_mir μ]
  congr 1
  funext U
  rw [polyAt_refl μ a U f,order_reflect]
  rfl

#print axioms BoundaryWords.point_sm
#print axioms BoundaryWords.point_add
#print axioms BoundaryWords.point_odd
#print axioms BoundaryWords.point_mirror

end BoundaryWords
end
