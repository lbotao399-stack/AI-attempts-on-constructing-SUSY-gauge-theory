import ChargeLimit.ContactFinitePart

/-! No a priori control on either scalar sequence. A completely
unspecified pointwise limit even acquires continuity from the proof. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {n : ℕ → ℕ+} {u : ℕ → ℝ} {A B : ℕ → ℂ} {F : ℕ → Dual}

theorem Exact.pointwise (h : Exact atTop n u F A) (hs : Cubes.Scaling atTop n u)
    (B : ℕ → ℂ) (D : 𝓢(Points 2,ℂ) → ℂ) :
    (∀ f, Tendsto (fun r => subtract F B r f) atTop (𝓝 (D f))) ↔
    Moderate atTop n u B ∧
      ∃ w, Tendsto (fun r => A r - B r) atTop (𝓝 w) ∧ ∀ f, D f = w * trace f := by
  constructor
  · intro hd
    have hb := h.necessary (B:=B) hs fun f => (hd f).cauchySeq.isBounded_range
    have he := h.extract hs hb (hd Cubes.probe)
    refine ⟨hb,_,he,fun f => ?_⟩
    have ht := tendsto_nhds_unique (hd f) (value_tendsto (h.finite hs hb he) f)
    rwa [_root_.smul_apply,smul_eq_mul,delta_apply f] at ht
  rintro ⟨hb,w,hw,hd⟩ f
  have ht := value_tendsto (h.finite hs hb hw) f
  rwa [_root_.smul_apply,smul_eq_mul,delta_apply,← hd] at ht

theorem Exact.strong_iff (h : Exact atTop n u F A) (hs : Cubes.Scaling atTop n u)
    (B : ℕ → ℂ) (D : Dual) :
    Tendsto (subtract F B) atTop (𝓝 D) ↔
    Moderate atTop n u B ∧
      ∃ w, Tendsto (fun r => A r - B r) atTop (𝓝 w) ∧ D = w • delta := by
  constructor
  · intro hd
    have hb := h.necessary (B:=B) hs fun f =>
      (value_tendsto hd f).cauchySeq.isBounded_range
    exact ⟨hb,(h.renormalized hs hb _).mp hd⟩
  exact fun ⟨hb,hw⟩ => (h.renormalized hs hb _).mpr hw

theorem Exact.cauchy_iff (h : Exact atTop n u F A) (hs : Cubes.Scaling atTop n u)
    (B : ℕ → ℂ) :
    (∀ f, CauchySeq fun r => subtract F B r f) ↔
      Moderate atTop n u B ∧ CauchySeq (fun r => A r - B r) := by
  constructor
  · intro hd
    have hb := h.necessary (B:=B) hs fun f => (hd f).isBounded_range
    obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (hd Cubes.probe)
    exact ⟨hb,(h.extract hs hb hw).cauchySeq⟩
  rintro ⟨hb,hw⟩ f
  obtain ⟨w,he⟩ := cauchySeq_tendsto_of_complete hw
  exact (value_tendsto (h.finite hs hb he) f).cauchySeq

end ChargeLimit.Contact
