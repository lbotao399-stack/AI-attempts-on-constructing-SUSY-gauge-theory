import D4Bridge.ChartOrigin

/-! Recover algebraic field equalities and single parity from all uncut point matrix elements. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

theorem point_ext (par : testParity C) (det : slotDetection C) {v w : V}
    (h : ∀ a b, C.point v a b = C.point w a b) : v = w := by
  have low (a b : J.resolution.smooth) :
      C.partForm a b false (v-w) + C.partForm a b true (v-w) = 0 := by
    change C.formAt a b (v-w) = 0
    rw [map_sub, sub_eq_zero]
    exact h _ _
  have high (a b : J.resolution.smooth) :
      C.partForm a b false (v-w) - C.partForm a b true (v-w) = 0 := by
    rw [← point_grade par]
    exact low _ _
  apply F.detects
  intro f p
  rw [← sub_eq_zero,← map_sub]
  refine det p (v-w) (part_zero ?_) f
  intro a b
  cases p
  · linear_combination (low a b)/2 + (high a b)/2
  · linear_combination (low a b)/2 - (high a b)/2

theorem point_even (par : testParity C) (det : slotDetection C) {v : V}
    (h : ∀ a b, C.point v a b =
       C.point v (Z.fields.grade.core a) (Z.fields.grade.core b)) : C.HasParity false v := by
  refine ⟨det true v (part_zero ?_),fun f hf => par false f hf v⟩
  intro a b
  have e := (h a b).trans (point_grade par v a b)
  change C.partForm a b false v + C.partForm a b true v = _ at e
  linear_combination e/2

theorem point_odd (par : testParity C) (det : slotDetection C) {v : V}
    (h : ∀ a b, C.point v a b =
       -C.point v (Z.fields.grade.core a) (Z.fields.grade.core b)) : C.HasParity true v := by
  refine ⟨det false v (part_zero ?_),fun f hf => par true f hf v⟩
  intro a b
  have e := h a b
  rw [point_grade par] at e
  change C.partForm a b false v + C.partForm a b true v = _ at e
  linear_combination e/2

#print axioms XuGap.NativeSchwartz.point_ext
#print axioms XuGap.NativeSchwartz.point_even
#print axioms XuGap.NativeSchwartz.point_odd
end XuGap.NativeSchwartz
