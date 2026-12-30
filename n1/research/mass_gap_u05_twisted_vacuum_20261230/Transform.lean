import TwistedVacuum.Cell

/-! Local gauge invariance with the actual seam at each boundary link. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]


def gauge (S : Axes) (g : Site n → SU2) (U : Config n) : Config n :=
  fun e => g e.1 * U e * (glue S e.1 e.2 (g (advance e.1 e.2)))⁻¹

theorem route_change (S : Axes) (g : Site n → SU2) (U : Config n) (x : Site n)
    {μ ν : Fin 4} (h : μ ≠ ν) :
    route S (gauge S g U) x μ ν =
      g x * route S U x μ ν * (glue S x μ (glue S x ν (g (advance (advance x μ) ν))))⁻¹ := by
  simp only [route,gauge,glue_other S x h,map_mul,map_inv,mul_assoc,inv_mul_cancel_left]

theorem cell_change (β : ℝ) (S : Axes) (g : Site n → SU2) (U : Config n) (x : Site n)
    {μ ν : Fin 4} (h : μ ≠ ν) :
    cell β S (gauge S g U) x μ ν = cell β S U x μ ν := by
  unfold cell
  rw [route_change S g U x h.symm, route_change S g U x h,
    advance_comm x ν μ, glue_comm S x ν μ, face_right, face_left]

theorem density_change (β : ℝ) (S : Axes) (g : Site n → SU2) (U : Config n) :
    density β S (gauge S g U) = density β S U := by
  unfold density
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ =>
    Finset.prod_congr rfl fun ν _ => ?_
  split
  · exact cell_change β S g U x (by omega)
  · rfl

theorem change_integral (S : Axes) (g : Site n → SU2) (F : Config n → ℝ) :
    (∫ U, F (gauge S g U) ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  let L : Config n := fun e => g e.1
  let R : Config n := fun e => (glue S e.1 e.2 (g (advance e.1 e.2)))⁻¹
  haveI := rightHaar
  unfold linkMeasure
  change (∫ U, F (L * U * R) ∂Measure.pi (fun _ : Link n => gaugeHaar)) = _
  rw [integral_mul_left_eq_self (fun U => F (U * R)) L, integral_mul_right_eq_self]

#print axioms TwistedVacuum.gauge
#print axioms TwistedVacuum.route_change
#print axioms TwistedVacuum.cell_change
#print axioms TwistedVacuum.density_change
#print axioms TwistedVacuum.change_integral

end TwistedVacuum
end
