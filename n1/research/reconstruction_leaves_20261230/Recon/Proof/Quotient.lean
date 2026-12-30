import Recon.Stmt.Family

/-! # The node `Quotient`: `P / D` without its removable zeros

`r` is the normal form of the meromorphic function `P / D`. A pole would make `|P / D|` large from each side,
but it is at most 1 inside the interval. -/

noncomputable section
open MeasureTheory Filter Set Topology

namespace Recon.Family

theorem quotient : Quotient := by
  intro lo hi D P lt aD aP le fin
  have mer : MeromorphicOn (fun x => P x / D x) (Icc lo hi) := fun x hx => (aP x hx).meromorphicAt.div (aD x hx).meromorphicAt
  have key : ∀ x ∈ Icc lo hi, AnalyticAt ℝ (toMeromorphicNFOn (fun x => P x / D x) (Icc lo hi)) x ∧
      (0 ≤ toMeromorphicNFOn (fun x => P x / D x) (Icc lo hi) x ∧ toMeromorphicNFOn (fun x => P x / D x) (Icc lo hi) x ≤ 1) ∧
      toMeromorphicNFOn (fun x => P x / D x) (Icc lo hi) x * D x = P x := by
    intro x hx
    set r := toMeromorphicNFOn (fun x => P x / D x) (Icc lo hi) with hr
    have nb : (𝓝[Icc lo hi \ {x}] x).NeBot := by
      have := (isPreconnected_Icc.preperfect_of_nontrivial ⟨lo, left_mem_Icc.2 lt.le, hi, right_mem_Icc.2 lt.le, lt.ne⟩) x hx
      rwa [AccPt, ← nhdsWithin_inter', inter_comm, ← diff_eq] at this
    have sub : 𝓝[Icc lo hi \ {x}] x ≤ 𝓝[≠] x := nhdsWithin_mono _ fun y hy => hy.2
    have mem : ∀ᶠ y in 𝓝[Icc lo hi \ {x}] x, y ∈ Icc lo hi \ {x} := self_mem_nhdsWithin
    have ne : ∀ᶠ y in 𝓝[≠] x, D y ≠ 0 := by
      rcases (aD x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
      · have c : ({y ∈ Icc lo hi | D y = 0} \ {x})ᶜ ∈ 𝓝 x := (fin.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
        obtain ⟨y, h1, h2, h3⟩ := (mem.and ((h.filter_mono nhdsWithin_le_nhds).and (mem_nhdsWithin_of_mem_nhds c))).exists
        exact absurd ⟨⟨h1.1, h2⟩, h1.2⟩ h3
      · exact h
    have eq : ∀ᶠ y in 𝓝[≠] x, r y = P y / D y := mer.toMeromorphicNFOn_eq_self_on_nhdNE hx
    have nf : MeromorphicNFAt r x := meromorphicNFOn_toMeromorphicNFOn _ _ hx
    have bd : ∀ᶠ y in 𝓝[Icc lo hi \ {x}] x, r y ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [mem, sub ne, sub eq] with y h1 h2 h3
      obtain ⟨p0, p1⟩ := le y h1.1
      rw [h3]
      exact ⟨div_nonneg p0 (p0.trans p1), div_le_one_of_le₀ p1 (p0.trans p1)⟩
    have an : AnalyticAt ℝ r x := by
      refine nf.order_nonneg_iff_analyticAt.1 (not_lt.1 fun neg => ?_)
      have t := (tendsto_norm_cobounded_atTop.comp (nf.meromorphicAt.tendsto_cobounded_of_order_neg neg)).mono_left sub
      obtain ⟨y, h1, h2⟩ := ((t.eventually_gt_atTop 1).and bd).exists
      rw [Function.comp_apply, Real.norm_of_nonneg h2.1] at h1
      exact absurd h2.2 (not_le.2 h1)
    have t (f : ℝ → ℝ) (h : ContinuousAt f x) : Tendsto f (𝓝[Icc lo hi \ {x}] x) (𝓝 (f x)) := h.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨an, isClosed_Icc.mem_of_tendsto (t r an.continuousAt) bd, ?_⟩
    refine tendsto_nhds_unique (t (fun y => r y * D y) (an.continuousAt.mul (aD x hx).continuousAt)) ((t P (aP x hx).continuousAt).congr' ?_)
    filter_upwards [sub ne, sub eq] with y h2 h3
    rw [h3, div_mul_cancel₀ _ h2]
  exact ⟨_, fun x hx => (key x hx).1, fun x hx => ⟨(key x hx).2.1.1, (key x hx).2.1.2, (key x hx).2.2⟩⟩

example : Quotient := quotient

end Recon.Family
#print axioms Recon.Family.quotient
