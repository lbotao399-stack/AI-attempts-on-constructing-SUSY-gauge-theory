import TargetProductAtlas.LinearPairing
import TargetProductAtlas.SupportSpace

/-! A bound on an ordered compact passes to the pairing and gives continuity in the induced Schwartz topology. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {A : ArrayForm (Sites k)} {g : ℕ → ℕ} {f b : TestSpace (Sites k)}

variable {K : Set (Sites k)}

def localPairing (A : ArrayForm (Sites k)) (g : ℕ → ℕ) (hg : StrictMono g)
    (h : ∀ f ∈ testsOn K, HasPairing A g f) :
    supportModule K →ₗ[ℂ] ℂ where
  toFun f := pairingValue A g f.val
  map_add' f b := pairing_add hg (h f.val f.property) (h b.val b.property)
  map_smul' z f := pairing_smul hg z (h f.val f.property)

theorem continuous_pairing (hg : StrictMono g) (h : ∀ f ∈ testsOn K, HasPairing A g f)
    (hb : UniformBound A K) : Continuous (localPairing A g hg h) := by
  obtain ⟨C,s,H⟩ := hb
  have h₁ (f : supportModule K) : ‖localPairing A g hg h f‖ ≤ C * gauge s f.val :=
    (h _ f.property).bound hg (H.mono fun _ hm => hm.mono fun _ hn => hn _ f.property)
  have hc : Continuous fun f : supportModule K => C * gauge s f.val :=
    continuous_const.mul ((gauge_continuous s).comp continuous_subtype_val)
  have hz : Tendsto (fun f : supportModule K => C * gauge s f.val) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero,tendsto_iff_dist_tendsto_zero]
  simp only [dist_zero_right]
  exact squeeze_zero (fun _ => norm_nonneg _) h₁ hz

end
end TargetReconstruction.UniformOrder
