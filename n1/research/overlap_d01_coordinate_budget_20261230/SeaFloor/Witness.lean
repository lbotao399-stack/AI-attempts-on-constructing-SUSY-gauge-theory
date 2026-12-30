import SeaFloor.Selection

/-! One coordinate, fixed before observing the field, works for every open path from its site and every final colour. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def witnessed (s : ActualU1ResidualStage) (j : Slot s.reference.geometry.n)
    {y : Site s.reference.geometry.n} (p : Walk j.1 y) (b : Fin 3) : Family s :=
  pairedFamily s (reroot p j.2.2 b (readRow s j))

theorem witness_control (j : Slot s.reference.geometry.n)
    {y : Site s.reference.geometry.n} (p : Walk j.1 y) (b : Fin 3) :
    Controlled s (witnessed s j p b) 1 :=
  paired_control (controlled_root p j.2.2 b (read_control j))

include hs in
theorem one_slot :
    ∃ j : Slot s.reference.geometry.n,
      s.mass * gain s.reference.geometry.n ≤ budget s (readRow s j) ∧
      ∀ {y : Site s.reference.geometry.n} (p : Walk j.1 y) (b : Fin 3), j.1 ≠ y →
        let f := readRow s j
        let g := witnessed s j p b
        let tag := signTag (s:=s) p j.2.2 b
        best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
        best s f g (MeasurableSpace.comap tag inferInstance) = budget s f ∧
        IsGreatest (positive_scores s f g (MeasurableSpace.comap tag inferInstance))
          (budget s f / 2) := by
  obtain ⟨j,hj⟩ := select_coordinate hs
  exact ⟨j,hj,fun {_} p b ne =>
    height_plus_sign hs p j.2.2 b ne (read_control j) (unit_root j) (read_chiral j)⟩

#print axioms XuGap.SeaFloor.witnessed
#print axioms XuGap.SeaFloor.witness_control
#print axioms XuGap.SeaFloor.one_slot

end XuGap.SeaFloor
