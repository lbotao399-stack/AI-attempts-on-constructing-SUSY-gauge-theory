import ChargeLimit.WardWeights

/-! Uniformity in a vanishing displacement follows from boundedness
on fixed ordered tests. This step uses compact support. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {j : Fin (k+1)}
variable {p : Marks L k} {D : 𝓢(Points k,ℂ) → ℂ}

lemma Reads.bounded (h : Reads L p D) (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) :
    ∃ C : ℝ, ∀ m, ‖sampled L p m f‖ ≤ C := by
  obtain ⟨C,hC⟩ := (h f hf).cauchySeq.isBounded_range.exists_norm_le
  exact ⟨C,fun n => hC _ (mem_range_self n)⟩

theorem Reads.moving (h : Reads L p D) (hf : TimeOrdered f) (v : Points k)
    {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (slide L p f v n (r n) - sampled L p n f) / (r n:ℂ))
      atTop (𝓝 (D (diff v f))) := by
  have hu (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ t in 𝓝 0, ∀ n,
      ‖slide L p (diff v f) v n t - slide L p (diff v f) v n 0‖ < ε := by
    simp only [slide_zero]
    exact small_map _ h.bounded (diff_supported hf v) (-v) he
  simpa only [slide_zero,sub_add_cancel,zero_add] using
    (secant_limit hp hr _ _ (slide_derivative L p f v) hu).add
      (h _ (diff_supported hf v))

def stepped (a : ℝ) (p : Weights N (k+1)) (j : Fin (k+1)) (μ : Fin 4)
    (g : 𝓢(Points (k+1),ℂ)) :=
  (a:ℂ)^(4*k+3) * ∑ y, edge a g j μ y * p y

end ChargeLimit.LatticeWard
