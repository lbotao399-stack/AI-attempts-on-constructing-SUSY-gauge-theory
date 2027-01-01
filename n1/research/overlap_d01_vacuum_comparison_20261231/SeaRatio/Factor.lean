import SeaZero.Word
import Mathlib.Algebra.Polynomial.FieldDivision

/-! A nonreal test root distinguishes an interior eigenvalue of the massless squared overlap. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open Polynomial
def level (t m : ℝ) : ℝ := t + (1 - t) * m ^ 2

def parcel (t : ℝ) : ℂ[X] := C (t : ℂ) + C (1 - (t : ℂ)) * X ^ 2

theorem parcel_eval (t : ℝ) (z : ℂ) :
    eval z (parcel t) = t + (1 - (t : ℂ)) * z ^ 2 := by
  simp [parcel]

theorem parcel_real (t m : ℝ) :
    eval (m : ℂ) (parcel t) = (level t m : ℂ) := by
  simp [parcel_eval,level]

theorem parcel_one (t : ℝ) : eval 1 (parcel t) = 1 := by
  rw [parcel_eval]
  ring

theorem parcel_ne (t : ℝ) : parcel t ≠ 0 := by
  intro h
  have t := parcel_one t
  rw [h,eval_zero] at t
  exact zero_ne_one t

theorem isolated {t u : ℝ} {z : ℂ} (hz : (parcel t).IsRoot z) :
    (parcel u).IsRoot z ↔ u = t := by
  refine ⟨fun hu => ?_,fun e => e.symm ▸ hz⟩
  rw [IsRoot.def,parcel_eval] at hz hu
  apply Complex.ofReal_injective
  linear_combination (1 - (t:ℂ)) * hu - (1 - (u:ℂ)) * hz

theorem distinct_parcel {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ∃ z : ℂ, (parcel t).IsRoot z ∧ rootMultiplicity z (parcel t) = 1 := by
  let z := Complex.I * (Real.sqrt (t/(1-t)) : ℂ)
  have hp : 0 < t/(1-t) := div_pos ht (sub_pos.mpr hu)
  have hn : z ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')
  have h₁ : 1 - (t:ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hu.ne))
  have he : (parcel t).IsRoot z := by
    rw [IsRoot.def,parcel_eval]
    dsimp [z]
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt hp.le]
    push_cast
    field_simp
    ring
  have hs : ¬ (derivative (parcel t)).IsRoot z := by
    simp [IsRoot.def,parcel,derivative_C_mul,derivative_X_pow,h₁,hn]
  refine ⟨z,he,le_antisymm (le_of_not_gt ?_) ((rootMultiplicity_pos (parcel_ne t)).mpr he)⟩
  exact fun h => hs ((one_lt_rootMultiplicity_iff_isRoot (parcel_ne t)).mp h).2

#print axioms XuGap.SeaRatio.level
#print axioms XuGap.SeaRatio.parcel
#print axioms XuGap.SeaRatio.parcel_eval
#print axioms XuGap.SeaRatio.parcel_real
#print axioms XuGap.SeaRatio.parcel_one
#print axioms XuGap.SeaRatio.parcel_ne
#print axioms XuGap.SeaRatio.isolated
#print axioms XuGap.SeaRatio.distinct_parcel

end XuGap.SeaRatio
