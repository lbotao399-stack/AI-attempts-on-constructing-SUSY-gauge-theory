import ChargeLimit.TransportRun

/-! An arbitrary filter of cutoffs. The price and ratio conditions need hold only eventually. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

variable {ι : Type*} {l : Filter ι} {a : ι → Run}

structure Schedule (l : Filter ι) (a : ι → Run) : Prop where
  valid : ∀ᶠ i in l, (a i).Valid
  scale : Tendsto (fun i => (a i).scale) l atTop
  bare : Tendsto (fun i => (a i).ε) l (𝓝 0)

namespace Schedule

lemma error (h : Schedule l a) : Tendsto (fun i => (a i).error) l (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 9/10)).comp h.scale)
  have hu := (ht.const_mul (3/200:ℝ)).add h.bare
  rw [mul_zero,zero_add] at hu
  exact hu

lemma small (h : Schedule l a) : ∀ᶠ i in l, (a i).error ≤ 1/10 :=
  h.error.eventually (ge_mem_nhds (by norm_num))

lemma fit (h : Schedule l a) :
    ∀ᶠ i in l, Close (a i).u (a i).v (a i).error := by
  filter_upwards [h.valid,h.small] with i hi hs
  exact hi.close hs

theorem total (h : Schedule l a) :
    Tendsto (fun i => gap (a i).u (a i).v) l (𝓝 0) := by
  have hu := h.error.const_mul 13
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ hu
  · unfold gap
    positivity
  filter_upwards [h.fit] with i hi
  exact hi.gap_le

end Schedule

end ChargeLimit.Transport
