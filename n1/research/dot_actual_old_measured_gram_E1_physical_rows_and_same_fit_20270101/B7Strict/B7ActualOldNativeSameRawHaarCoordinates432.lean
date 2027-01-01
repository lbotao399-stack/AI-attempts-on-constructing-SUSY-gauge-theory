import B7ActualOldNativePhysicalEdgePartition432
import B7ActualOldDoubledHaarProductMeasure432
import Mathlib.MeasureTheory.Group.Measure

/-! Exact full original physical link Haar on 2n under the actual odd-node
two-half coordinate split. Not the interacting gauge density. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01

local instance old_haar_right :
    Measure.IsMulRightInvariant XuGap.ActualSU2HaarU01.haar := by
  constructor
  intro u
  let μ:=Measure.map (·*u) XuGap.ActualSU2HaarU01.haar
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_mul_const u).aemeasurable
  exact XuGap.ActualSU2HaarU01.haar_unique μ

variable {n:ℕ} [NeZero n] [n.AtLeastTwo]
local instance : Fintype (Unused n) := by
  unfold Unused
  exact Fintype.ofFinite _

def sameRawCoordinates :
    Config (2*n) ≃ ((Config n)×(Config n))×(Unused n→SU2) :=
  B7ActualOldDoubledHaarCoordinates.productCoordinates actualEdgePartition

theorem sameRawCoords_first (U : Config (2*n)) (e:Link n) :
    (sameRawCoordinates U).1.1 e=U (alpha e)*U (delta e) := rfl

theorem sameRawHaar :
    MeasurePreserving (sameRawCoordinates (n:=n)) (linkMeasure (2*n))
      (((linkMeasure n).prod (linkMeasure n)).prod
        (Measure.pi (fun _ : Unused n=>gaugeHaar))) :=
  B7ActualOldDoubledHaarCoordinates.product_coordinates_measure gaugeHaar actualEdgePartition

end B7ActualOldNativeDoubledNode
