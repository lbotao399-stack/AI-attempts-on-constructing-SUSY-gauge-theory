import OddShell.DottedShear

/-! Two complementary charts for the full determinant-one action. The vanishing pivot needs only one extra shear. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

open scoped Classical

theorem spinShear.of_lower (M : Module.End ℂ WeylPair) (hM : unitSpin M)
    (hc : M (spinUnit 0) 1 ≠ 0) :
    M = spinShear true ((M (spinUnit 0) 0-1)/M (spinUnit 0) 1) *
      spinShear false (M (spinUnit 0) 1) *
      spinShear true ((M (spinUnit 1) 1-1)/M (spinUnit 0) 1) := by
  unfold unitSpin at hM
  have e (x : WeylPair) (i : Fin 2) :
      M x i = x 0 * M (spinUnit 0) i + x 1 * M (spinUnit 1) i := by
    conv_lhs => rw [← spinUnit_expansion x]
    simp
  apply LinearMap.ext
  intro x
  funext i
  rw [e x i]
  fin_cases i <;> simp [Module.End.mul_apply,spinShear] <;> field_simp
  · linear_combination - (x 1) * hM
  ring

theorem spinShear.generate (D : Module.End ℂ WeylPair → Prop)
    (step : ∀ b w, D (spinShear b w)) (mul : ∀ M N, D M → D N → D (M*N))
    (M : Module.End ℂ WeylPair) (h : unitSpin M) : D M := by
  have pivot (A : Module.End ℂ WeylPair) (ha : unitSpin A)
      (hc : A (spinUnit 0) 1 ≠ 0) : D A := by
    rw [spinShear.of_lower A ha hc]
    exact mul _ _ (mul _ _ (step _ _) (step _ _)) (step _ _)
  by_cases hc : M (spinUnit 0) 1 ≠ 0
  · exact pivot _ h hc
  replace hc := not_ne_iff.mp hc
  have hd : unitSpin (spinShear false 1 * M) := by
    simp [spinShear,unitSpin,Module.End.mul_apply]
    unfold unitSpin at h
    linear_combination h
  have he : (spinShear false 1 * M) (spinUnit 0) 1 ≠ 0 := by
    simp [spinShear,Module.End.mul_apply,hc]
    intro hz
    simp [unitSpin,hz,hc] at h
  have eq : spinShear false (-1) * (spinShear false 1 * M) = M := by
    ext x i
    fin_cases i <;> simp [Module.End.mul_apply,spinShear]
  exact eq ▸ mul _ _ (step false (-1)) (pivot _ hd he)

#print axioms XuGap.NativeSchwartz.spinShear.of_lower
#print axioms XuGap.NativeSchwartz.spinShear.generate
end XuGap.NativeSchwartz
