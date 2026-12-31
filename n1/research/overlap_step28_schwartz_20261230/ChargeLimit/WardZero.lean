import ChargeLimit.ChamberMaps

/-! A countable test of convergence to zero on ordered profiles.
The jet bound too is tested just on a fixed countable family. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.Ordered
variable {k : ℕ} {Q : ℕ → 𝓢(Points k,ℂ) →L[ℂ] ℂ}

def SampleZero (Q : ℕ → 𝓢(Points k,ℂ) →L[ℂ] ℂ) :=
  ∀ n, SampleBound (fun m => (Q m).domRestrict (localTests k n)) ∧
    ∀ i, Tendsto (fun m => Q m (sampleAt k n i).val) atTop (𝓝 0)

theorem sampleZero_iff :
    SampleZero Q ↔ ∀ f, TimeOrdered f → Tendsto (fun m => Q m f) atTop (𝓝 0) := by
  constructor
  · intro h f hf
    obtain ⟨n,hn⟩ := order_iff_local.mp hf
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨i,hi⟩ := (h n).1.close ⟨f,hn⟩ (ε/2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp ((h n).2 i) _ (half_pos hε)] with m hm
    exact lt_of_le_of_lt (dist_triangle _ _ _)
      (by simpa only [add_halves] using! add_lt_add (hi m) hm)
  intro h n
  refine ⟨sampleBound_iff.mpr ?_,fun i => h _ (local_order _)⟩
  intro f
  obtain ⟨C,hC⟩ := (h _ (local_order f)).cauchySeq.isBounded_range.exists_norm_le
  exact ⟨C,fun n => hC _ (mem_range_self n)⟩

end ChargeLimit.Ordered
