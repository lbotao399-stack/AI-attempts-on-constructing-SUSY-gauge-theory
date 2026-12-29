import D4Bridge.SpinWords

/-! Represent a pullback of any paired first row by a linear form on the tensor, including the chart at infinity. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {m n : ℕ}
theorem pair_row (m n : ℕ) (a b : ℂ) :
    ∃ p : Module.Dual ℂ (BiSpin m n), ∀ u d, p (spinPairPower m n u d) =
      (a * u 0 + b * u 1)^m * (conj a * d 0 + conj b * d 1)^n := by
  by_cases ha : a = 0
  · subst a
    refine ⟨(b^m * conj b^n) • (LinearMap.proj
      (Fin.last m,Fin.last n) : Module.Dual ℂ (BiSpin m n)), fun u d => ?_⟩
    simp [spinPairPower,spinPower,mul_pow]
    ring
  · refine ⟨(a^m * conj a^n) • pairFunctional m n (b/a),fun u d => ?_⟩
    have hc : conj a ≠ 0 := by simpa
    have r : a * (u 0 + b/a * u 1) = a * u 0 + b * u 1 := by field_simp; ring
    have s : conj a * (d 0 + conj (b/a) * d 1) = conj a*d 0 + conj b*d 1 := by
      rw [map_div₀]
      field_simp
      ring
    rw [← r,← s,LinearMap.smul_apply,smul_eq_mul,pair_pure,mul_pow,mul_pow]
    ring

theorem row_expand (M : Module.End ℂ WeylPair) (z : ℂ) (u : WeylPair) :
    M u 0 + z * M u 1 =
      (M (spinUnit 0) 0 + z * M (spinUnit 0) 1) * u 0 +
      (M (spinUnit 1) 0 + z * M (spinUnit 1) 1) * u 1 := by
  conv_lhs => rw [← spinUnit_expansion u]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem dotted_expand (M : Module.End ℂ WeylPair) (z : ℂ) (d : WeylPair) :
    dottedMap M d 0 + conj z * dottedMap M d 1 =
      conj (M (spinUnit 0) 0 + z * M (spinUnit 0) 1) * d 0 +
      conj (M (spinUnit 1) 0 + z * M (spinUnit 1) 1) * d 1 := by
  simpa [dottedMap] using congrArg conj (row_expand M z (conj d))

theorem pair_row_pull (m n : ℕ) (M : Module.End ℂ WeylPair) (z : ℂ) :
    ∃ p : Module.Dual ℂ (BiSpin m n), ∀ u d, p (spinPairPower m n u d) =
      pairFunctional m n z (spinPairPower m n (M u) (dottedMap M d)) := by
  obtain ⟨p,h⟩ := pair_row m n (M (spinUnit 0) 0 + z * M (spinUnit 0) 1)
    (M (spinUnit 1) 0 + z * M (spinUnit 1) 1)
  exact ⟨p,fun u d => by rw [pair_pure,row_expand M z u,dotted_expand M z d,h]⟩

#print axioms XuGap.NativeSchwartz.pair_row
#print axioms XuGap.NativeSchwartz.row_expand
#print axioms XuGap.NativeSchwartz.dotted_expand
#print axioms XuGap.NativeSchwartz.pair_row_pull
end XuGap.NativeSchwartz
