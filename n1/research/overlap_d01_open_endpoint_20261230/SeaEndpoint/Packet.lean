import SeaEndpoint.Frozen

/-! An arbitrary finite sum of paths from one root is fixed at any other endpoint. Visits to that endpoint and repeated links are allowed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y)

theorem packet_fixed (hne : x ≠ y) {ι : Type*} (a : Fin 3)
    (I : Finset ι) (z : ι → ℂ) (q : ι → Route x) :
    FixedAt y (SeaRoots.packet (x,a) I z q) := by
  intro u U
  induction I using Finset.induction_on with
  | empty => simp [SeaRoots.packet,pull]
  | @insert j K hj ih =>
    unfold SeaRoots.packet at *
    rw [Finset.sum_insert hj,Pi.add_apply,Pi.add_apply,
      Pi.smul_apply,Pi.smul_apply,pull_add,pull_scale,ih]
    simp only [ray,path_fixed hne (q j).path (q j).spin a u U]

#print axioms XuGap.SeaEndpoint.packet_fixed

end XuGap.SeaEndpoint
