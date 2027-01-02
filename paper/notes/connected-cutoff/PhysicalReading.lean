import Calibration
import PhysicalKernel
import Paper.Partition

/-! # Physical massless overlap with all ordered gluino insertions

Use the Grassmann coordinates and orientation of Paper.Target.
Only the auxiliary realization of the CAR needs a total order. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra

/-- Keep the component equality test fixed when ordering the Fock basis. -/
abbrev componentOrder (N : ℕ+) : LinearOrder (Component N) :=
  let l := LinearOrder.lift' (Fintype.equivFin (Component N))
    (Fintype.equivFin (Component N)).injective
  let d : DecidableEq (Component N) := inferInstance
  { l with
    toDecidableEq := d
    compare_eq_compareOfLessAndEq := by
      have h : d = l.toDecidableEq := Subsingleton.elim _ _
      rw [h]
      exact l.compare_eq_compareOfLessAndEq }

attribute [local instance] componentOrder
variable {N : ℕ+}

def amplitude (cut : Lattice N) (U : GaugeField N) (x : Grassmann N) : ℂ :=
  inner ℂ (filled (physicalQ N) (physicalJ N))
    (acts (rawSource (physicalJ N) (physicalJ_skew N) x)
      (filled (physicalP cut U) (physicalJ N)))

theorem physical_reading (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (x : Grassmann N) :
    amplitude cut U x * massIntegral N =
      berezin (gaussian (onSpin chargeConj * overlap cut U) * x) := by
  have a := oriented_sea (physicalJ_skew N) (physicalJ_orthogonal N)
    (physicalJ_unitary N) (physicalP_projection cut U h) (physicalP_intertwines cut U h)
    (physicalQ_projection N) (physicalQ_intertwines N) x
  rw [physical_kernel cut U h,physical_reference,massless] at a
  exact a

theorem physical_vacuum (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    inner ℂ (filled (physicalQ N) (physicalJ N)) (filled (physicalP cut U) (physicalJ N)) =
      gluinoIntegral cut U 0 0 := by
  have a := physical_reading cut U h 1
  have b := gluino_berezin cut U h 0
  rw [massless] at b
  rw [amplitude,map_one (rawSource (physicalJ N) (physicalJ_skew N)),act_one,mul_one,b] at a
  exact mul_right_cancel₀ mass_ne a

end
end Paper.Occupied
