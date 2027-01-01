import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import ActualOldCompactCutLocusSymmetricRebound432

/-! A genuine actual finite common-left squared-angle minimum
cannot contain any antipodal compact SU2 site. Use its exact
symmetric derivative on the positive interval, not an illegal
ordinary derivative of angle at the antipode. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactMeanMinNoAntipode432(h:I→SU2)(c:SU2)
    (hmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)
    (i:I):angle (c*h i)≠Real.pi:=by
  let f:ℝ→ℝ:=fun t=>∑j:I,actualOldCompactSymAngle432 (c*h j) t
  let d:I→ℝ:=fun j=>if angle (c*h j)=Real.pi then -4*Real.pi else 0
  have hd:HasDerivAt f (∑j:I,d j) 0:=by
    unfold f
    apply HasDerivAt.fun_sum
    intro j _
    exact actualOldCompactSymAngleDerivative432 (c*h j)
  have heq:∀t:ℝ,0≤t→t≤1→f t=
      actualOldCompactMeanAngleCost432 h (actualFrameExpGroup (t • actualOldCutLocusDirection432)*c)+
      actualOldCompactMeanAngleCost432 h (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*c):=by
    intro t ht0 ht1
    unfold f actualOldCompactMeanAngleCost432
    simp_rw [actualOldCompactSymAngleEq432 _ t ht0 (ht1.trans (by linarith [Real.one_le_pi_div_two]))]
    rw [Finset.sum_add_distrib]
    simp [mul_assoc]
  have h0:f 0=2*actualOldCompactMeanAngleCost432 h c:=by
    rw [heq 0 (by norm_num) (by norm_num)]
    simp [actualOldFrameExpGroupZero432] <;> ring
  have hloc:IsLocalMinOn f (Set.Icc 0 1) 0:=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨ht0,ht1⟩:=ht
    rw [h0,heq t ht0 ht1]
    linarith [hmin (actualFrameExpGroup (t • actualOldCutLocusDirection432)*c),
      hmin (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*c)]
  have ht:(1:ℝ)∈posTangentConeAt (Set.Icc 0 1) (0:ℝ):=by
    apply mem_posTangentConeAt_of_segment_subset
    simp only [zero_add,segment_eq_Icc zero_le_one]
    exact Set.Subset.rfl
  have hn:=hloc.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt ht
  have hn':0≤∑j:I,d j:=by simpa [ContinuousLinearMap.toSpanSingleton_apply] using hn
  intro hcontra
  have hle:(∑j:I,d j)≤∑j:I,if j=i then -4*Real.pi else 0:=by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj:j=i
    · subst j
      simp [d,hcontra]
    · simp only [if_neg hj]
      unfold d
      split <;> linarith [Real.pi_pos]
  simp at hle
  linarith [Real.pi_pos]

theorem actualOldCompactMeanMinChordLtTwo432(h:I→SU2)(c:SU2)
    (hmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)
    (i:I):chord (c*h i)<2:=
  actualOldCompactChordLtTwoFromAngle432 _
    (lt_of_le_of_ne (Real.arccos_le_pi _) (actualOldCompactMeanMinNoAntipode432 h c hmin i))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactMeanMinNoAntipode432
