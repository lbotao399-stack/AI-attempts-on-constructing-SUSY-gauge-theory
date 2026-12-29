import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Curl (13) in the real slice y₁ = -conj z₂, y₂ = conj z₁. Only exchange, a sign
change and a simultaneous quarter turn of the normalized angular measure are used. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1600000

structure CurlSphere where
  X : Type
  [ms : MeasurableSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  z : Fin 2 → X → ℂ
  unit : ∀ x, z 0 x * conj (z 0 x) + z 1 x * conj (z 1 x) = 1
  sq : ∀ i, Integrable (fun x => z i x * conj (z i x)) μ
  flip : X ≃ᵐ X
  swap : X ≃ᵐ X
  turn : X ≃ᵐ X
  hflip : MeasurePreserving flip μ μ
  hswap : MeasurePreserving swap μ μ
  hturn : MeasurePreserving turn μ μ
  flip₁ : ∀ x, z 0 (flip x) = -z 0 x
  flip₂ : ∀ x, z 1 (flip x) = z 1 x
  swap₁ : ∀ x, z 0 (swap x) = z 1 x
  turnZ : ∀ i x, z i (turn x) = Complex.I * z i x

attribute [local instance] CurlSphere.ms CurlSphere.prob
variable (S : CurlSphere)

theorem CurlSphere.diagonal (i : Fin 2) :
    (∫ x, S.z i x * conj (S.z i x) ∂S.μ) = 1/2 := by
  have h := S.hswap.integral_comp' (fun x => S.z 0 x * conj (S.z 0 x))
  simp only [S.swap₁] at h
  have e := (integral_add (S.sq 0) (S.sq 1)).symm
  simp only [S.unit,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at e
  rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl|rfl
  · linear_combination (e - h) / 2
  · linear_combination (e + h) / 2

theorem CurlSphere.off (i j : Fin 2) (h : i ≠ j) :
    (∫ x, S.z i x * conj (S.z j x) ∂S.μ) = 0 := by
  have e := S.hflip.integral_comp' (fun x => S.z i x * conj (S.z j x))
  rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> decide) with rfl|rfl <;> try contradiction
  all_goals
    simp only [S.flip₁,S.flip₂,map_neg,neg_mul,
      mul_neg,integral_neg] at e
    linear_combination -e / 2

theorem CurlSphere.opposite (i j : Fin 2) :
    (∫ x, conj (S.z i x) * conj (S.z j x) ∂S.μ) = 0 := by
  have e := S.hturn.integral_comp' (fun x => conj (S.z i x) * conj (S.z j x))
  simp only [S.turnZ,map_mul,Complex.conj_I,mul_mul_mul_comm (-Complex.I) _ (-Complex.I),
    neg_mul_neg,Complex.I_mul_I,neg_one_mul,integral_neg] at e
  linear_combination -e / 2

theorem CurlSphere.odd (i : Fin 2) :
    (∫ x, conj (S.z i x) ∂S.μ) = 0 := by
  have e := S.hturn.integral_comp' (fun x => conj (S.z i x))
  simp only [S.turnZ,map_mul,Complex.conj_I,integral_const_mul] at e
  have ne : -Complex.I - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  exact (mul_eq_zero.mp (show (-Complex.I - 1) * (∫ x, conj (S.z i x) ∂S.μ) = 0 by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left ne

#print axioms XuGap.NativeSchwartz.CurlSphere
#print axioms XuGap.NativeSchwartz.CurlSphere.diagonal
#print axioms XuGap.NativeSchwartz.CurlSphere.off
#print axioms XuGap.NativeSchwartz.CurlSphere.opposite
#print axioms XuGap.NativeSchwartz.CurlSphere.odd
end XuGap.NativeSchwartz
