import SeaHopping.Row

/-! Resolve the forward trace into ordered pairings and check the distinct supports of both undressed profiles. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem read_pair (A B : Op n) (j : Slot n) :
    pairing A (B j) (unitRow j) = (B * A) j j := by
  simp [pairing,unitRow,dotProduct,Matrix.mulVec,Matrix.one_apply,Matrix.mul_apply]

theorem one_trace (U : Config n) (μ : Fin 4) (A : Op n) :
    Matrix.trace (forward U μ * A) =
      ∑ j : Slot n, pairing A (walkRow μ j U) (unitRow j) := by
  simp_rw [← forward_row,read_pair]
  rfl

theorem walk_support (μ : Fin 4) (j k : Slot n) (U : Config n)
    (e : walkRow μ j U k ≠ 0) :
    k.1 = advance j.1 μ ∧ otherSpin μ j.2.1 = k.2.1 := by
  by_contra d
  exact e (by simp [walkRow,SeaRoots.segment,slotRow,d])

omit [NeZero n] in
theorem partner_support (j k : Slot n) (e : partnerRow (unitRow j) k ≠ 0) :
    k.1 = j.1 ∧ k.2.2 = j.2.2 := by
  by_contra d
  apply e
  simp [partnerRow,unitRow,Matrix.mulVec,Matrix.one_apply,dotProduct,ActualFiniteSU2OverlapU01.charge,liftSpin,d]

theorem bare_disjoint (hn : 2 ≤ n) (μ : Fin 4) (j k : Slot n) (U : Config n)
    (e : walkRow μ j U k ≠ 0) : partnerRow (unitRow j) k = 0 := by
  by_contra d
  exact edge_open hn j.1 μ ((partner_support j k d).1.symm.trans (walk_support μ j k U e).1)

#print axioms XuGap.SeaHopping.read_pair
#print axioms XuGap.SeaHopping.one_trace
#print axioms XuGap.SeaHopping.walk_support
#print axioms XuGap.SeaHopping.partner_support
#print axioms XuGap.SeaHopping.bare_disjoint

end XuGap.SeaHopping
