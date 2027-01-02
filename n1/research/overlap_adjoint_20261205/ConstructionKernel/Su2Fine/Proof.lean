import Su2Fine.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 SeaRoots
open ActualU1WilsonGapAlgebraU01 (Switch)

theorem proveWilsonLaw : WilsonLaw where
  chord := sharp_chord
  face := face_chord
  closedSwitch := closed_switch
  slack := sharp_slack
  spectrum := wilson_interval
  shifted := shifted_overlap
  gradientIdentity := wilson_form
  gradientBound := gradient_upper

theorem proveCellLaw : CellLaw where
  lineIdentity := line_identity
  wholeCube := cube_bound
  allSpins := all_cells
  internalSigns := inside
  paths := tree_error
  sum := error_square
  transport := compare_norm
  polynomial := cell_bound

theorem proveLiftLaw : LiftLaw where
  rank := dimensions
  translation := undo
  tests := change_tests
  quadraticCoefficient := fine_part
  noise := centered_action
  originalIntegral := actual_integral
  precision := lifted_precision
  skew := full_skew
  realPart := lifted_form

theorem proveFineInverseLaw : FineInverseLaw where
  bound := accretive
  inverse := all_admitted
  allOutcomes := all_fibers

end XuGap.Su2Construction.Fine
end
