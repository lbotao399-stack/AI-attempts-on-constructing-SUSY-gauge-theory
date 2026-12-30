import VacuumTests.Line
import XuGap.AxisMotion

/-! A local zero of a translation matrix element propagates along any future direction. Two such lines connect arbitrary points. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

def localZero (S : JointSpectrum H) (u v : H) (x : Momentum) : Prop :=
  ∀ᶠ y : Momentum in 𝓝 x, ⟪u,S.move y v⟫_ℂ = 0

omit [CompleteSpace H] in
theorem propagate (S : JointSpectrum H) (u v : H) {x d : Momentum}
    (h : localZero S u v x) (hd : forward d) (t : ℝ) :
    localZero S u v (x + t • d) := by
  have hc : Continuous (fun y : Momentum => y - t • d) := by fun_prop
  have e : ∀ᶠ y in 𝓝 (x + t • d), localZero S u v (y - t • d) := by
    apply (hc.tendsto _).eventually
    rw [add_sub_cancel_right]
    exact Eventually.eventually_nhds h
  filter_upwards [e] with y hy
  let b := y - t • d
  have he (s : ℝ) :
      ⟪S.move (-b) u,S.move (s • d) v⟫_ℂ = ⟪u,S.move (b + s • d) v⟫_ℂ := by
    rw [S.move_inner,neg_neg,S.move_add,ContinuousLinearMap.mul_apply]
  have hs : Tendsto (fun s : ℝ => b + s • d) (𝓝 0) (𝓝 b) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun s : ℝ => b + s • d)).tendsto 0
  have hl := positive_line S (S.move (-b) u) v hd (by
    simp only [he]
    exact hs.eventually hy) t
  rw [he,show b + t • d = y from sub_add_cancel _ _] at hl
  exact hl

theorem forward_delay (x : Momentum) : ∃ s : ℝ, forward (x + s • axis 0) := by
  let s := ‖(splitPosition x).2‖ - (splitPosition x).1
  refine ⟨s,?_⟩
  have h : splitPosition (x + s • axis 0) = splitPosition x + s • coordinateAxis 0 := rfl
  rw [forward,h]
  simp [coordinateAxis,s]

omit [CompleteSpace H] in
theorem translation_unique (S : JointSpectrum H) (u v : H) {x : Momentum}
    (h : localZero S u v x) (y : Momentum) : ⟪u,S.move y v⟫_ℂ = 0 := by
  obtain ⟨s,hs⟩ := forward_delay (y - x)
  have ht : forward (axis 0) := by
    change ‖(coordinateAxis 0).2‖ ≤ (coordinateAxis 0).1
    simp [coordinateAxis]
  have h1 := propagate S u v (propagate S u v h hs 1) ht (-s)
  rw [one_smul,neg_smul,← add_assoc,add_sub_cancel,add_neg_cancel_right] at h1
  unfold localZero at h1
  exact h1.self_of_nhds

#print axioms XuGap.VacuumTests.localZero
#print axioms XuGap.VacuumTests.propagate
#print axioms XuGap.VacuumTests.forward_delay
#print axioms XuGap.VacuumTests.translation_unique

end XuGap.VacuumTests
