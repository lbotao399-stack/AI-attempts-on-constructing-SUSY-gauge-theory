import ChargeLimit.UltravioletAnnulus

/-! Direct route from an ordered limit. The test can be complex and
need not be nonnegative. No comparison to free fields is assumed. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

theorem from_ordered (h : L.Converges) (hg : Before g) {s : ℕ → ℝ} {c : ℂ}
    (hp : ∀ q, 0 < s q) (hs : Tendsto s atTop (𝓝[>] 0)) (hc : c ≠ 0)
    (he : Tendsto (fun q => pairAt L.table g 2 (s q)) atTop (𝓝 c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∀ᶠ n in atTop, Detected δ ε M L n := by
  have hv := norm_pos_iff.mpr hc
  obtain ⟨b,B,δ,hb,_,hd,hw⟩ := locate hg (half_pos hv)
  refine ⟨(2*b)^6/4*δ,by positivity,?_⟩
  have ht : ∀ᶠ q in atTop, ∀ᶠ n in atTop, Large b B δ (s q) L n := by
    filter_upwards [he.norm.eventually (lt_mem_nhds (half_lt_self hv))] with q hq
    have hu : Tendsto (fun n => pairAt (L.finiteTable n) g 2 (s q)) atTop
        (𝓝 (pairAt L.table g 2 (s q))) :=
      (h.limit pairLabels _ (scaled_order hg (hp q)).ordered2).const_mul _
    filter_upwards [hu.norm.eventually (lt_mem_nhds hq),
      h.spacing.eventually (gt_mem_nhds (hp q))] with n hn ha
    exact hw (hp q) L n (h.positive n) ha.le hn.le
  exact fun _ hε M => annulus (R:=fun _ => L) (j:=id) h.spacing hs hp hb ht hε M

theorem estimates (h : L.Converges) (hg : Before g) (he : EuclideanEstimates L.table g 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∀ᶠ n in atTop, Detected δ ε M L n := by
  obtain ⟨s,c,hp,hs,hc,ht,_⟩ := he
  exact from_ordered h hg hp hs hc ht

end ChargeLimit.Ultraviolet
