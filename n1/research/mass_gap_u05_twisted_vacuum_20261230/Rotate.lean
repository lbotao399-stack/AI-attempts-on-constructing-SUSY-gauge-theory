import TwistedVacuum.Clifford
import TwistedVacuum.SiteBlock

/-! The reflection action on one complete spin-color block. -/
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
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

theorem rotate_unit' (a : Fin 4) : rotateSpin a * star (rotateSpin a) = 1 := by
  have h := rotate_unit a
  rw [rotate_star,neg_mul] at h
  rwa [rotate_star,mul_neg]

def reflected (a : Fin 4) : FiberM →ₗ[ℂ] FiberM where
  toFun H := -(fiberSpin (rotateSpin a) * H * star (fiberSpin (rotateSpin a)))
  map_add' X Y := by rw [mul_add,add_mul,neg_add]
  map_smul' z X := by simp only [mul_smul_comm,smul_mul_assoc,smul_neg,RingHom.id_apply]

theorem reflected_term {a μ : Fin 4} {k l : Bool} (Z : ColorM)
    (h : rotateSpin a * hopping μ k = -(hopping μ l * rotateSpin a)) :
    reflected a (term μ k Z) = term μ l Z := by
  change -(fiberSpin _ * (fiberSpin _ * fiberColor Z) * _) = _
  rw [← Matrix.mul_assoc,fiberSpin_mul,h,fiberSpin_neg,neg_mul,neg_mul,neg_neg,
    ← fiberSpin_mul,Matrix.mul_assoc _ (fiberSpin _),fiber_spin_color_commute,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (fiberSpin _),fiberSpin_star,
    fiberSpin_mul,rotate_unit',fiberSpin_one,mul_one,term]

theorem reflected_grading (a : Fin 4) :
    reflected a (fiberSpin gradingSpin) = fiberSpin gradingSpin := by
  change -(fiberSpin _ * fiberSpin _ * _) = _
  rw [fiberSpin_star,fiberSpin_mul,rotate_grading,fiberSpin_neg,neg_mul,neg_neg,
    fiberSpin_mul,Matrix.mul_assoc,rotate_unit',mul_one]

theorem term_star (μ : Fin 4) (k : Bool) (Z : ColorM) :
    star (term μ k Z) = term μ (!k) (star Z) := by
  rw [term,star_mul,fiberSpin_star,fiberColor_star,hop_star,← fiber_spin_color_commute,term]

#print axioms TwistedVacuum.rotate_unit'
#print axioms TwistedVacuum.reflected
#print axioms TwistedVacuum.reflected_term
#print axioms TwistedVacuum.reflected_grading
#print axioms TwistedVacuum.term_star

end TwistedVacuum
end
