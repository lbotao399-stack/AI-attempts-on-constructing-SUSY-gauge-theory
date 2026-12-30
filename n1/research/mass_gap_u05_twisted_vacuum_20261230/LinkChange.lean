import TwistedVacuum.GaugeFrame
import TwistedVacuum.Transform

/-! The site changes act through the seam transition before passing to the adjoint representation. -/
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
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

theorem magnetic_gauge {S : Axes} {μ : Fin 4} (h : μ ∈ S)
    (g : Site n → SU2) (U : Config n) (x : Site n) :
    Magnetic.seamLink (gauge S g U) x μ =
      g x * Magnetic.seamLink U x μ * (g (advance x μ))⁻¹ := by
  by_cases e : (coord x μ).val + 1 = n
  · simp only [Magnetic.seamLink,gauge,glue,h,e,and_self,ite_true,turn,MulAut.conj_apply]
    group
  · simp [Magnetic.seamLink,gauge,glue,e]

theorem dressed_gauge (S : Axes) (g : Site n → SU2) (U : Config n) (μ : Fin 4) (x : Site n) :
    dressed S (gauge S g U) μ x =
      adMatrix (g x) * dressed S U μ x * star (adMatrix (g (advance x μ))) := by
  by_cases h : μ ∈ S
  · simp only [dressed,if_pos h,magnetic_gauge h,adjoint_mul,adjoint_inverse]
  · simp only [dressed,if_neg h,gauge,no_glue h,MulAut.one_apply,adjoint_mul,adjoint_inverse,
      mul_smul_comm,smul_mul_assoc]

theorem walk_gauge (S : Axes) (g : Site n → SU2) (U : Config n) (μ : Fin 4) :
    walk S (gauge S g U) μ = gaugeFrame g * walk S U μ * star (gaugeFrame g) := by
  rw [walk_block,gaugeFrame,walk_block,blockShift_star,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.refl_symm,Equiv.trans_refl,Equiv.refl_apply,
    fiberColor_star,fiberColor_mul,dressed_gauge]
  rfl

#print axioms TwistedVacuum.magnetic_gauge
#print axioms TwistedVacuum.dressed_gauge
#print axioms TwistedVacuum.walk_gauge

end TwistedVacuum
end
