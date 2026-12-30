import PairObserver.Positive

/-! The occupied graph uses the original Dirac operator, massive equation and row constraints on the actual configuration. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)

include ha

theorem Catalog.eliminates (I : Finset L) (t : 0 < p I) (x y : vec (Slot n)) :
    constrained (overlap U) (massive U m) (C.U I) x y ↔ act (C.cell I) y = x := by
  obtain ⟨a⟩ := C.old I t
  exact eliminate a.left a.right (center_right β m U ha C.mass) (massive_unit β U m ha C.mass)

theorem Catalog.real_kinetic (I : Finset L) (t : 0 < p I)
    {d : ℝ} (h : C.price I ≤ d) (x y : vec (Slot n))
    (v : constrained (overlap U) (massive U m) (C.U I) x y) :
    ‖act (overlap U) x‖^2 ≤ d^2 * ‖y‖^2 :=
  C.uniform I t (fine_circle ha) (center_right β m U ha C.mass)
    (fine_mass U m) (massive_unit β U m ha C.mass) h x y v

theorem Catalog.real_energy (I : Finset L) (t : 0 < p I)
    {d q : ℝ} (h : C.price I ≤ d) (x : vec (Slot n))
    (v : graphLow C (overlap U) (massive U m) I q x) :
    ‖act (overlap U) x‖^2 ≤ d^2 * q * ‖x‖^2 :=
  C.energy I t (fine_circle ha) (center_right β m U ha C.mass)
    (fine_mass U m) (massive_unit β U m ha C.mass) h x v

#print axioms PairObserver.Catalog.eliminates
#print axioms PairObserver.Catalog.real_kinetic
#print axioms PairObserver.Catalog.real_energy

end PairObserver
end
