import ChargeLimit.SequenceKernel

/-! Cauchy and boundedness tests on every decomposable Schwartz
function give the respective conclusion on every joint test. -/
noncomputable section
open Paper MeasureTheory Filter Set SchwartzKernel
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ}

variable {G H : Joint k}

lemma Slotted.sub (h : Slotted G) (g : Slotted H) : Slotted (G-H) := by
  intro f i
  obtain ⟨L,hL⟩ := h f i
  obtain ⟨M,hM⟩ := g f i
  refine ⟨L-M,?_⟩
  funext x
  exact congrArg₂ (·-·) (congrFun hL x) (congrFun hM x)

lemma Slotted.smul (h : Slotted G) (c : ℂ) : Slotted (c • G) := by
  intro f i
  obtain ⟨L,hL⟩ := h f i
  refine ⟨c • L,?_⟩
  funext x
  exact congrArg (c • ·) (congrFun hL x)

theorem packet_cauchy (G : ℕ → Joint k) (hs : ∀ n, Slotted (G n))
    (hg : ∀ f, CauchySeq fun n => G n (packetTest f))
    (φ : 𝓢(Points k,ℂ)) : CauchySeq fun n => G n φ := by
  rw [Metric.cauchySeq_iff]
  by_contra! hn
  obtain ⟨ε,he,hn⟩ := hn
  choose a ha b hb hd using hn
  have ht : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  have hu : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  let R (n : ℕ) := G (a n) - G (b n)
  have hz (f : Fin k → Test) : Tendsto (fun n => R n (packetTest f)) atTop (𝓝 0) := by
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (hg f)
    have hh := (hx.comp ht).sub (hx.comp hu)
    rw [sub_self] at hh
    exact hh
  have h := packet_zero R (fun n => (hs _).sub (hs _)) hz φ
  obtain ⟨n,ht'⟩ := (Metric.tendsto_nhds.mp h ε he).exists
  rw [dist_zero_right] at ht'
  exact (hd n).not_gt (by rw [dist_eq_norm]; exact ht')

theorem packet_bounded (G : ℕ → Joint k) (hs : ∀ n, Slotted (G n))
    (hg : ∀ f, ∃ C : ℝ, ∀ n, ‖G n (packetTest f)‖ ≤ C)
    (φ : 𝓢(Points k,ℂ)) : ∃ C : ℝ, ∀ n, ‖G n φ‖ ≤ C := by
  by_contra! hn
  choose a ha using fun j => hn ((node j)⁻¹)
  let R (j : ℕ) := (node j : ℂ) • G (a j)
  have hz (f : Fin k → Test) : Tendsto (fun n => R n (packetTest f)) atTop (𝓝 0) := by
    obtain ⟨C,hC⟩ := hg f
    have ht := (node_tendsto.mono_right nhdsWithin_le_nhds).mul_const C
    rw [zero_mul] at ht
    refine squeeze_zero_norm (fun n => ?_) ht
    change ‖(node n : ℂ) • G (a n) (packetTest f)‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (node_pos n).le]
    exact mul_le_mul_of_nonneg_left (hC _) (node_pos n).le
  have h := packet_zero R (fun n => (hs _).smul _) hz φ
  obtain ⟨n,ht⟩ := (Metric.tendsto_nhds.mp h 1 one_pos).exists
  rw [dist_zero_right] at ht
  change ‖(node n : ℂ) • G (a n) φ‖ < 1 at ht
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (node_pos n).le] at ht
  rw [mul_comm] at ht
  exact ((inv_lt_iff_one_lt_mul₀ (node_pos n)).mp (ha n)).not_ge ht.le

end ChargeLimit.Heat
