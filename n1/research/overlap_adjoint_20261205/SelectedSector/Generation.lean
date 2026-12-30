import SelectedSector.Shear
import XuGap.NativeOriginalB7SpinAxes947
import XuGap.NativeOriginalB7CompactDottedFrame947

/-! Cover the missing triangular chart by one extra elementary
operation. There is no excluded pole in the normalized spin sphere. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

theorem elementary_chart (T : Module.End ℂ WeylPair) (h : unitSpin T)
    (hc : T (spinUnit 0) 1 ≠ 0) :
    T = elementary true ((T (spinUnit 0) 0 - 1) / T (spinUnit 0) 1) *
      elementary false (T (spinUnit 0) 1) *
      elementary true ((T (spinUnit 1) 1 - 1) / T (spinUnit 0) 1) := by
  apply nativeOriginal_spinMap_ext
  intro i
  ext j
  unfold unitSpin at h
  unfold spinUnit at h hc
  fin_cases i <;> fin_cases j <;>
    simp [Module.End.mul_apply,elementary,spinUnit,Pi.single_apply] <;>
    field_simp
  first | ring1 | linear_combination -h

theorem elementary_generate {p : Module.End ℂ WeylPair → Prop}
    (shear : ∀ i z, p (elementary i z))
    (mul : ∀ M N, p M → p N → p (M*N)) {T : Module.End ℂ WeylPair} (h : unitSpin T) :
    p T := by
  have regular (U : Module.End ℂ WeylPair) (e : unitSpin U) (hu : U (spinUnit 0) 1 ≠ 0) :
      p U := by
    rw [elementary_chart U e hu]
    exact mul _ _ (mul _ _ (shear _ _) (shear _ _)) (shear _ _)
  by_cases hc : T (spinUnit 0) 1 = 0
  · let U := elementary false 1 * T
    have e : unitSpin U := by
      unfold unitSpin at *
      simp [U,Module.End.mul_apply,elementary]
      linear_combination h
    have hu : U (spinUnit 0) 1 ≠ 0 := by
      simp [U,Module.End.mul_apply,elementary,hc]
      intro he
      simp [unitSpin,he,hc] at h
    have k := mul _ U (shear false (-1)) (regular U e hu)
    rwa [show U = _ from rfl,←mul_assoc,elementary_mul,neg_add_cancel,
      elementary_zero,one_mul] at k
  exact regular T h hc

theorem inverse_det {u : WeylPair} (hu : spinRay u 0 = 1) :
    unitSpin (nativeInverseDottedFrame u) := by
  simpa [unitSpin,nativeInverseDottedFrame,spinUnit,Pi.single_apply,sub_neg_eq_add] using
    nativeDottedFrame_norm hu

#print axioms XuGap.SelectedSector.elementary_chart
#print axioms XuGap.SelectedSector.elementary_generate
#print axioms XuGap.SelectedSector.inverse_det
end XuGap.SelectedSector
