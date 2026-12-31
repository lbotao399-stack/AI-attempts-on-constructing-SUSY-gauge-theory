import ChargeLimit.WardShift

/-! Pointwise bounded ordered samples imply uniform continuity
along a small translation of any fixed ordered test, simultaneously
at every regulator. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}

def BoundedAt (L : Regulators) (k : ℕ) :=
  ∀ (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    ∃ C : ℝ, ∀ m, ‖L.correlation l f m‖ ≤ C

def ConvergesAt (L : Regulators) (D : Data) (k : ℕ) :=
  ∀ (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    Tendsto (L.correlation l f) atTop (𝓝 (D.get l f))

lemma at_order (hl : L.Converges) (k : ℕ) : ConvergesAt L L.table k :=
  fun l g hg => hl.limit l g hg

lemma ConvergesAt.bounded {D : Data} (h : ConvergesAt L D k) : BoundedAt L k := by
  intro l g hg
  obtain ⟨C,hC⟩ := (h l g hg).cauchySeq.isBounded_range.exists_norm_le
  exact ⟨C,fun n => hC _ (Set.mem_range_self n)⟩

theorem small_map (Q : ℕ → 𝓢(Points k,ℂ) →L[ℂ] ℂ)
    (hl : ∀ g, TimeOrdered g → ∃ C : ℝ, ∀ m, ‖Q m g‖ ≤ C)
    (hf : TimeOrdered f) (v : Points k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ m, ‖Q m (shift f v t) - Q m f‖ < ε := by
  obtain ⟨n,hn⟩ := common_panel hf v
  have h0 := hn.self_of_nhds
  rw [shift_zero] at h0
  have hb : SampleBound (fun m => (Q m).domRestrict (localTests k n)) :=
    sampleBound_iff.mpr fun g => hl _ (local_order g)
  obtain ⟨J,M,hJ⟩ := hb.extend
  have hs : Tendsto (fun t => shift f v t - f) (𝓝 0) (𝓝 0) := by
    simpa [shift_zero] using (((shift_continuous hf.1 v).tendsto 0).sub_const f)
  have ht : Tendsto (fun t => (M:ℝ) * jetSum J (shift f v t - f)) (𝓝 0) (𝓝 0) := by
    simpa [jetSum] using (((jetSum_continuous J).continuousAt.tendsto.comp hs).const_mul (M:ℝ))
  filter_upwards [hn,ht.eventually (gt_mem_nhds he)] with t h ht'
  intro m
  rw [← map_sub]
  exact (hJ ⟨_,(localTests k n).sub_mem h h0⟩ m).trans_lt ht'

theorem small_shift (hl : BoundedAt L k) (hf : TimeOrdered f) (l : Fin k → Paper.Field)
    (v : Points k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ m, ‖L.correlation l (shift f v t) m - L.correlation l f m‖ < ε :=
  small_map (L.functional l) (hl l) hf v he

end ChargeLimit.LatticeWard
