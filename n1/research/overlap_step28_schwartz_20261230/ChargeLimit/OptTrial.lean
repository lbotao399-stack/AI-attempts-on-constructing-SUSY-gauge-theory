import ChargeLimit.OptFiber

/-! One-sided scalar comparison. Arbitrary normalized errors tending to zero are allowed. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

def Trial (f : ℝ → ℝ) (r : ℝ) :=
  ∃ b : ℝ → ℝ, Tendsto b (𝓝[≠] 0) (𝓝 r) ∧ ∀ᶠ t in 𝓝[≠] 0, f t / t^2 ≤ b t

variable {f g : ℝ → ℝ} {r s : ℝ}

lemma Trial.quadratic (h : Trial f r) : Quadratic f := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨r+1,?_⟩
  filter_upwards [he,hb.eventually (ge_mem_nhds (show r < r+1 by linarith))] with t ht h
  exact ht.trans h

lemma Trial.compare [l.NeBot] (h : Trial f r) (ha : Approach l)
    (ht : Tendsto (fun t => f t / t^2) l (𝓝 s)) : s ≤ r := by
  obtain ⟨b,hb,he⟩ := h
  exact le_of_tendsto_of_tendsto ht (hb.mono_left ha) (he.filter_mono ha)

theorem Trial.of_le (h : Tendsto (fun t => g t / t^2) (𝓝[≠] 0) (𝓝 r))
    (he : ∀ᶠ t in 𝓝[≠] 0, f t ≤ g t) : Trial f r :=
  ⟨_,h,he.mono fun t ht => div_le_div_of_nonneg_right ht (sq_nonneg t)⟩

theorem Trial.of_approximate (h : Tendsto (fun t => g t / t^2) (𝓝[≠] 0) (𝓝 r))
    {e : ℝ → ℝ} (hε : Tendsto e (𝓝[≠] 0) (𝓝 0))
    (he : ∀ᶠ t in 𝓝[≠] 0, f t ≤ g t + t^2 * e t) : Trial f r := by
  have hl := h.add hε
  rw [add_zero] at hl
  refine ⟨_,hl,?_⟩
  filter_upwards [he,show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin] with t ht hn
  have hh := div_le_div_of_nonneg_right ht (sq_nonneg t)
  rwa [add_div,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)] at hh

theorem by_action (k : Tangent U A) (hr : Rooted U u) (hc : u 0 = 1)
    (h : Trial (fun t => Tree.wilson (u t)) (effective A / 4)) :
    Tangent u (Forest.optimum N A) := by
  apply automatic k hr hc h.quadratic
  intro l hl ha D hd
  linarith [h.compare ha (hd.action ha)]

end ChargeLimit.Optimum
