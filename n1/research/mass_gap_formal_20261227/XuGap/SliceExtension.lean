import XuGap.SliceTruncate

/-!
# Testing smooth-domain identities on pairs of finite energy intervals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (e : GapScale)

theorem JointSpectrum.rescaled_norm (u : S.resolution.smooth) :
    ‖(u:H)‖ ≤ 2 * (S.rescaledPieces e).p 2 u := by
  apply le_of_tendsto ((S.rescale e).resolution.exhaustive u).norm
  exact Eventually.of_forall fun n => by
    simpa only [S.sliceRead,UnitResolution.slice,ContinuousLinearMap.sum_apply] using
      (S.rescaledPieces e).read_bound n u

theorem JointSpectrum.slice_ext {u v : H}
    (h : ∀ j w, ⟪(S.sliceInput e j w : H),u⟫_ℂ = ⟪(S.sliceInput e j w : H),v⟫_ℂ) :
    u = v := by
  have he (j : ℕ) : (S.rescale e).resolution.band j u = (S.rescale e).resolution.band j v := by
    apply ext_inner_left ℂ
    intro w
    rw [← (S.rescale e).band_self,← (S.rescale e).band_self]
    exact h j w
  have ha := (S.rescale e).resolution.exhaustive u
  simp_rw [he] at ha
  exact tendsto_nhds_unique ha ((S.rescale e).resolution.exhaustive v)

variable {S e} {A B : Module.End ℂ S.resolution.smooth}

theorem SmoothBound.truncate (h : SmoothBound (S.rescaledPieces e) A)
    (u : S.resolution.smooth) :
    Tendsto (fun n => (A ((S.sliceIn e n).includeBand u) : H)) atTop (𝓝 (A u : H)) := by
  obtain ⟨r,C,_,hc⟩ := h 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun n => 2 * (C * (S.rescaledPieces e).p r
      (u - (S.sliceIn e n).includeBand u))) atTop (𝓝 0) by
      simpa using ((S.sliceTail_zero e r u).const_mul C).const_mul 2)
  rw [norm_sub_rev,← Submodule.coe_sub,← map_sub]
  exact (S.rescaled_norm e _).trans (mul_le_mul_of_nonneg_left (hc _) (by norm_num))

theorem SmoothBound.slices (h : SmoothBound (S.rescaledPieces e) A)
    (g : SmoothBound (S.rescaledPieces e) B) (c : ℂ)
    (he : ∀ j k u v, ⟪(S.sliceInput e j u : H),(A (S.sliceInput e k v) : H)⟫_ℂ =
      c * ⟪(S.sliceInput e j u : H),(B (S.sliceInput e k v) : H)⟫_ℂ) :
    A = c • B := by
  have hk (k : ℕ) (v : H) : A (S.sliceInput e k v) = c • B (S.sliceInput e k v) := by
    apply Subtype.ext
    apply S.slice_ext e
    intro j u
    rw [Submodule.coe_smul_of_tower,inner_smul_right,he]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower]
  refine tendsto_nhds_unique (h.truncate x) (((g.truncate x).const_smul c).congr' ?_)
  filter_upwards with n
  simp only [S.sliceIn_sum,map_sum,hk,← Finset.smul_sum,Submodule.coe_smul_of_tower]

#print axioms XuGap.JointSpectrum.rescaled_norm
#print axioms XuGap.JointSpectrum.slice_ext
#print axioms XuGap.SmoothBound.truncate
#print axioms XuGap.SmoothBound.slices

end XuGap
