import ChargeLimit.RadialContinuation

/-! Removal of the spectral cutoff after compact Euclidean smearing.
The bound is obtained on the product of a closed scale interval and
the entire support, including its boundary. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ} {F : Functional k} {g : 𝓢(Bundle k,ℂ)}
    {f : 𝓢(Points k,ℂ)}

theorem Restricted.remove_cutoff (h : Restricted F) (hg : g 0 = 1) (hf : TimeOrdered f) :
    Tendsto (fun n => ∫ x, f x * regularized F g (node n) (Paper.euclidean x)) atTop
      (𝓝 (∫ x, f x * continuation F (Paper.euclidean x))) := by
  let A (u : ℝ × Points k) := regularized F g u.1 (Paper.euclidean u.2)
  have ha (s : ℝ) (x : Points k) (hx : x ∈ tsupport f) : ContinuousAt A (s,x) :=
    (h.regularized_continuous g s ((chamber_iff _).mp (hf.2 hx))).comp
      (x:=(s,x)) (f:=fun u : ℝ × Points k => (u.1,Paper.euclidean u.2))
      ((continuous_fst.prodMk (euclidean_cont.comp continuous_snd)).continuousAt)
  obtain ⟨C,hc⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod hf.1.isCompact).exists_bound_of_continuousOn
    (f:=A) (fun y hy => (ha _ _ hy.2).continuousWithinAt)
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖*C) ?_
    ((f.continuous.integrable_of_hasCompactSupport hf.1).norm.mul_const _) ?_ ?_
  · intro n
    apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport f
    · exact f.continuous.continuousAt.mul ((ha (node n) x hx).comp
        (f:=fun y => (node n,y)) (continuous_const.prodMk continuous_id).continuousAt)
    refine (continuousAt_const (y:=(0:ℂ))).congr ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  · intro n
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hc (node n,x)
      ⟨⟨(node_pos n).le,(node_lt n).le⟩,subset_tsupport _ hx⟩) (norm_nonneg _)
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · have ht := (ha 0 x hx).tendsto.comp
      ((node_tendsto.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    simpa only [Function.comp_def,A,regularized_zero g F hg] using ht.const_mul (f x)
  simp [image_eq_zero_of_notMem_tsupport hx]

end ChargeLimit.Tubes
