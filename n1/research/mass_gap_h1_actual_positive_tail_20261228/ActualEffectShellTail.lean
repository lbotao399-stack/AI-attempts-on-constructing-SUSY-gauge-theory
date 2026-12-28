import XuGap.ActualBroadWeight
import XuGap.ActualMovingEffectSquare
import XuGap.ActualPositiveShellTail
import XuGap.CenterSum
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualEffect_shellTail (Q : FieldGraph H) (t E r : ℝ) (he : 0 < E) (hr : 0 < r)
    (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x) (hc : Continuous h) (hi : Integrable h) (h0 : 0 < h 0)
    (g : 𝓢(Momentum,ℂ))
    (hAvg : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      ∀ v : H, T.cut E v=v →
      (∫ x, actualBroadWeight h n x*
        (actualSpatialMatrix T (Q.effect t) v (splitPosition (r • shellShift τ x))).re) ≤ C*Real.sqrt τ*‖v‖^2) :
    Tendsto (fun j => shellRead g (shrinkingTransfer (r*E) j) (T.moving (Q.effect t) E r))
        atTop (𝓝 0) := by
  have hP : ‖T.cut E‖≤1 := T.cost (energySymbol_bounded E) 1 (fun p => by
    simp only [energySymbol]; split <;> simp)
  have hQ : ‖Q.effect t‖≤1 := Q.effect_contract t
  have hnorm (x : Momentum) : ‖T.moving (Q.effect t) E r x‖ ≤ 1 := by
    rw [JointSpectrum.moving]
    apply (T.transport_bound _ _).trans
    unfold compressed
    have hL : ‖T.cut E * Q.effect t‖ ≤ 1 := (norm_mul_le _ _).trans
      (by simpa using mul_le_mul hP hQ (norm_nonneg _) zero_le_one)
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hL hP (norm_nonneg _) zero_le_one)
  apply actualPositiveShellTail (T.moving (Q.effect t) E r) (T.moving_regular (Q.effect t) he.le r)
    hnorm g (shrinkingTransfer (r*E))
  intro ε hε
  obtain ⟨n,hn⟩ := actualBroadWeight_dominates h hp hc hi h0 g ε hε
  obtain ⟨C,hC,hbound⟩ := hAvg n
  let b (j : ℕ) := C*Real.sqrt (shrinkingTransfer (r*E) j)
  have hb : Tendsto b atTop (𝓝 0) := by
    have he' := shrinkingTransfer_limit (r*E)
    simpa [b] using (Real.continuous_sqrt.continuousAt.tendsto.comp he').const_mul C
  refine ⟨actualBroadWeight h n,actualBroadWeight_integrable h hi n,
    fun x => mul_nonneg (by positivity) (hp _),hn,b,hb,fun j => mul_nonneg hC (Real.sqrt_nonneg _),?_⟩
  intro j v
  let τ := shrinkingTransfer (r*E) j
  let u := T.cut E v
  have hu : T.cut E u=u := by rw [← ContinuousLinearMap.mul_apply,T.nested le_rfl]
  have hv : ‖u‖ ≤ ‖v‖ := by simpa using (T.cut E).le_of_opNorm_le hP v
  have hw : ∀ x, 0 ≤ actualBroadWeight h n x := fun x => mul_nonneg (by positivity) (hp _)
  have hiw := actualBroadWeight_integrable h hi n
  have hi1 : Integrable (fun x => actualBroadWeight h n x * ‖T.moving (Q.effect t) E r (shellShift τ x) v‖^2) := by
    apply (hiw.mul_const (‖v‖^2)).mono'
    · exact hiw.aestronglyMeasurable.mul ((((ContinuousLinearMap.apply ℂ H v).continuous.comp
        ((T.moving_regular (Q.effect t) he.le r).cont.comp (shellShift_cont τ))).norm).pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (hw x) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa using (T.moving (Q.effect t) E r (shellShift τ x)).le_of_opNorm_le (hnorm _) v) 2) (hw x)
  have hi2 : Integrable (fun x => actualBroadWeight h n x*
      (actualSpatialMatrix T (Q.effect t) u (splitPosition (r • shellShift τ x))).re) := by
    apply (hiw.mul_const (‖Q.effect t‖*‖u‖^2)).mono'
    · have hcont : Continuous (fun x => T.U (-splitPosition (r • shellShift τ x)) u) := by
        exact (T.U_strong u).comp ((splitPosition_continuous.comp (continuous_const.smul (shellShift_cont τ))).neg)
      exact hiw.aestronglyMeasurable.mul ((Complex.continuous_re.comp
        (hcont.inner ((Q.effect t).continuous.comp hcont))).aestronglyMeasurable)
    · filter_upwards with x
      rw [norm_mul,Real.norm_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (actualSpatialMatrix_bound T (Q.effect t) u _)) (hw x)
  refine (integral_mono hi1 hi2 (fun x => mul_le_mul_of_nonneg_left
    (actualMoving_effect_square T Q t E r he.le (shellShift τ x) v) (hw x))).trans ?_
  exact (hbound τ (shrinkingTransfer_pos (mul_pos hr he) j) u hu).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (mul_nonneg hC (Real.sqrt_nonneg _)))
#print axioms XuGap.actualEffect_shellTail
end XuGap
