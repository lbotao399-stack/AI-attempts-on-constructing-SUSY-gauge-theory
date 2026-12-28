import XuGap.ActualOriginalProductRows
import XuGap.ActualPointWindowEq13

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : JointSpectrum H)

theorem actualCore_eq_of_rawWindows (e : ℝ) (he : 0<e)
    (A B Aadj Badj : Module.End ℂ S.resolution.smooth)
    (ha : ∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(Aadj v:H)⟫_ℂ)
    (hb : ∀ u v:S.resolution.smooth,⟪(B u:H),(v:H)⟫_ℂ=⟪(u:H),(Badj v:H)⟫_ℂ)
    (h : ∀ j k (v:H), actualEnergyWindow S e j (A (actualRawWindowCore S e k v)) =
      actualEnergyWindow S e j (B (actualRawWindowCore S e k v))) : A=B := by
  have hk (k:ℕ) (v:H) : A (actualEvenWindowCore S e k v)=B (actualEvenWindowCore S e k v) := by
    apply Subtype.ext
    have hcut (n:ℕ) :
        S.cut (e*(2*((n:ℝ)+1))) (A (actualEvenWindowCore S e k v)) =
        S.cut (e*(2*((n:ℝ)+1))) (B (actualEvenWindowCore S e k v)) := by
      rw [←actualEvenWindow_sum S e he.le n,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact h (2*j) (2*k) v
    exact tendsto_nhds_unique ((actualEvenWindow_cut_tendsto S e he (A (actualEvenWindowCore S e k v):H)).congr'
        (Eventually.of_forall hcut)) (actualEvenWindow_cut_tendsto S e he (B (actualEvenWindowCore S e k v):H))
  have hc (n:ℕ) (v:H) : A (originalSmoothCut S (e*(2*((n:ℝ)+1))) v) =
      B (originalSmoothCut S (e*(2*((n:ℝ)+1))) v) := by
    rw [←actualEvenWindowCore_sum S e he.le n v,map_sum,map_sum]
    exact Finset.sum_congr rfl fun k _ =>hk k v
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_left (𝕜:=ℂ)
  intro u
  rw [inner_sub_left,sub_eq_zero]
  have e' (n:ℕ) :
      ⟪S.cut (e*(2*((n:ℝ)+1))) (v:H),(Aadj u:H)⟫_ℂ =
      ⟪S.cut (e*(2*((n:ℝ)+1))) (v:H),(Badj u:H)⟫_ℂ := by
    change ⟪(originalSmoothCut S (e*(2*((n:ℝ)+1))) v:H),(Aadj u:H)⟫_ℂ =
      ⟪(originalSmoothCut S (e*(2*((n:ℝ)+1))) v:H),(Badj u:H)⟫_ℂ
    rw [←ha,←hb,hc]
  rw [ha,hb]
  exact tendsto_nhds_unique (((actualEvenWindow_cut_tendsto S e he (v:H)).inner tendsto_const_nhds).congr'
      (Eventually.of_forall e')) ((actualEvenWindow_cut_tendsto S e he (v:H)).inner tendsto_const_nhds)

#print axioms XuGap.ActualUltraPreHilbert.actualCore_eq_of_rawWindows
end ActualUltraPreHilbert
end XuGap
