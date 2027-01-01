import ChargeLimit.FlatCost.Sign

/-! The comparison uses the complete overlap on the physical slice. The Hilbert–Schmidt and relative Hilbert–Schmidt bounds hold simultaneously. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}
open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

open Relative (core dirac)

theorem dirac_cost (h : Budget cut r (A-core cut) (1/1024)) (ha : Tube A) :
    Cost cut r (dirac A) (flat cut) 1153 := by
  have hl := sign h (Propagator.wilson_free cut) ha (tube (Tail.safe cut trivial_regular))
  have hs := (Cost.pure r (Propagator.spin_free cut gammaFive)).mul hl
  rw [CStarRing.norm_of_mem_unitary (Tail.chir_unit N)] at hs
  rw [← Relative.cold]
  exact (((Cost.one cut r).add hs).real (1/2:ℝ)).mono (by norm_num)

theorem difference (h : Budget cut r (A-core cut) (1/1024)) (ha : Tube A) :
    Budget cut r (dirac A - flat cut) 1153 :=
  (dirac_cost h ha).delta.mono (sub_le_self _ (cap_nn _ _))

theorem overlap_cost {V : GaugeField N} (hv : Paper.Regular V)
    (h : Budget cut r (hermitianWilson cut V - core cut) (1/1024)) :
    Budget cut r (overlap cut V - flat cut) 1153 := by
  rw [← Relative.physical cut hv]
  exact difference h (tube (Tail.safe cut hv))

end ChargeLimit.FlatCost
