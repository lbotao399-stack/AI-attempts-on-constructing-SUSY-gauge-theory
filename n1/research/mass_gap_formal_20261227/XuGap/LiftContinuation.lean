import XuGap.LiftEdge

/-!
# Closed-subspace continuation and differentiated sums up to the real axis
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem upper_submodule (S : Submodule ℂ X) (hc : IsClosed (S : Set X))
    {f : ℂ → X} {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ upperTime, ∃ v, HasDerivWithinAt f v upperTime z)
    (hz : ∀ t : ℝ, |t| < r → f t ∈ S) (t : ℝ) : f t ∈ S := by
  haveI : IsClosed (S : Set X) := hc
  let Q : X →L[ℂ] X ⧸ S := S.mkQ.mkContinuous 1 (fun x => by
    rw [one_mul]; exact Submodule.Quotient.norm_mk_le S x)
  have h (z : ℂ) (hp : 0 < z.im) : f z ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    apply upper_unique (f := Q ∘ f) hr _ _ z hp
    · intro w hw
      obtain ⟨v,hv⟩ := hd w hw
      exact ⟨Q v,Q.hasFDerivAt.comp_hasDerivWithinAt _ hv⟩
    · exact fun u hu => (Submodule.Quotient.mk_eq_zero S).mpr (hz _ hu)
  let g (u : ℝ) := (t : ℂ) + (u : ℂ) * Complex.I
  have hg (u : ℝ) (hu : 0 < u) : 0 < (g u).im := by simpa [g] using hu
  have ht : Tendsto g (𝓝[>] 0) (𝓝[upperTime] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hk : Continuous g := by unfold g; fun_prop
      simpa [g] using (hk.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hg u hu).le
  obtain ⟨v,hv⟩ := hd (t:ℂ) (show 0 ≤ (t:ℂ).im from le_rfl)
  refine hc.mem_of_tendsto (hv.continuousWithinAt.tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact h _ (hg u hu)

theorem upper_series {f d : ℕ → ℂ → X}
    (hd : ∀ j w, HasDerivAt (f j) (d j w) w)
    (hf : ∀ w ∈ upperTime, Summable fun j => f j w)
    (hb : ∀ R : ℝ, 0 < R → ∃ k : ℕ → ℝ, Summable k ∧
      ∀ j w, w ∈ upperTime → ‖w‖ ≤ R → ‖d j w‖ ≤ k j)
    (z : ℂ) (hz : z ∈ upperTime) :
    HasDerivWithinAt (fun w => ∑' j, f j w) (∑' j, d j z) upperTime z := by
  let R := ‖z‖+1
  obtain ⟨k,hk,h⟩ := hb R (by unfold R; positivity)
  let V := upperTime ∩ Metric.closedBall 0 R
  have hc : Convex ℝ V := (convex_halfSpace_im_ge 0).inter (convex_closedBall 0 R)
  have hi : z ∈ Metric.ball 0 R := by simp [R]
  have hV : ∀ᶠ w in 𝓝[upperTime \ {z}] z, w ∈ V ∧ w ≠ z := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hi)] with w hw hm
    exact ⟨⟨hw.1,Metric.ball_subset_closedBall hm⟩, hw.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ha : Tendsto (fun w => ∑' j, slope (f j) z w)
      (𝓝[upperTime \ {z}] z) (𝓝 (∑' j, d j z)) := by
    refine tendsto_tsum_of_dominated_convergence hk
      (fun j => hasDerivWithinAt_iff_tendsto_slope.mp (hd j z).hasDerivWithinAt) ?_
    filter_upwards [hV] with w hw
    intro j
    have H := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f j) (f' := d j) (fun u _ => (hd j u).hasDerivWithinAt)
      (fun u hu => h j u hu.1 (by simpa using hu.2))
      ⟨hz,Metric.ball_subset_closedBall hi⟩ hw.1
    rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_sub_pos_iff.mpr hw.2)]
    rwa [mul_comm]
  refine ha.congr' ?_
  filter_upwards [hV] with w hw
  simp only [slope_def_module]
  rw [← (hf w hw.1.1).tsum_sub (hf z hz)]
  exact ((hf w hw.1.1).sub (hf z hz)).tsum_const_smul _

#print axioms XuGap.upper_submodule
#print axioms XuGap.upper_series

end XuGap
