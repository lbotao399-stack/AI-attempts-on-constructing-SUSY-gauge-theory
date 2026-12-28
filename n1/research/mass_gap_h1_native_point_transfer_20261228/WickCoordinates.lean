import D4Bridge.AnnularShape

/-! Euclidean coordinates dual to the four spinor derivatives. The time derivative has coefficient i because the chosen site law uses −i. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000

def realCoordinate (j : Fin 4) : SmoothFour :=
  ⟨(Complex.ofRealCLM.comp (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ)),
    show ContDiff ℝ ∞ _ from (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ)).contDiff⟩

theorem partial_coordinate (i j : Fin 4) :
    shapePartial (euclidAxis i) (realCoordinate j) =
      if i = j then 1 else 0 := by
  apply Subtype.ext
  funext x
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ)
  change fderiv ℝ L x (euclidAxis i) = _
  rw [L.hasFDerivAt.fderiv]
  change ((euclidAxis i j : ℝ) : ℂ) = _
  rw [euclidAxis_read]
  split <;> simp

def wickPartial (i j : Fin 2) : Module.End ℂ SmoothFour :=
  pauliEntry (Y := Module.End ℂ SmoothFour) (fun k => (wickPhase k)⁻¹ • shapePartial (euclidAxis k)) i j

def wickCoordinate (i j : Fin 2) : SmoothFour :=
  (1/2:ℂ) • pauliEntry (Y := SmoothFour) (fun k => wickPhase k • realCoordinate k) j i

set_option maxHeartbeats 2400000 in
theorem wick_coordinate (i j k l : Fin 2) :
    wickPartial i j (wickCoordinate k l) = if (i,j) = (k,l) then 1 else 0 := by
  have m : Complex.I * ((2:ℂ)⁻¹ * Complex.I) = -(2:ℂ)⁻¹ := by
    rw [mul_left_comm,Complex.I_mul_I,mul_neg_one]
  simp only [Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [wickCoordinate,wickPartial,pauliEntry,wickPhase,partial_coordinate,
      LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Complex.inv_I,
      smul_add,smul_sub,smul_smul,neg_mul,mul_neg,div_mul_eq_mul_div,m,Complex.I_mul_I] <;>
    module

#print axioms XuGap.NativeSchwartz.realCoordinate
#print axioms XuGap.NativeSchwartz.partial_coordinate
#print axioms XuGap.NativeSchwartz.wickPartial
#print axioms XuGap.NativeSchwartz.wickCoordinate
#print axioms XuGap.NativeSchwartz.wick_coordinate
end XuGap.NativeSchwartz
