import TargetProductPeriods.TwoScales

/-! Canonical inner limits with a fallback off the set of good rows. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

def capLimit (x : ℕ → ℂ) := limUnder atTop x

theorem Disk.cap {x : ℕ → ℂ} {C : ℝ} (h : Disk x C) :
    Tendsto x atTop (𝓝 (capLimit x)) ∧ ‖capLimit x‖ ≤ C := by
  obtain ⟨z,hz,hb⟩ := h
  have he : capLimit x = z := hz.limUnder_eq
  rw [he]
  exact ⟨hz,hb⟩

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem ReadsTo.cap {u : Factors k} {z : ℂ} (h : ReadsTo A u z) :
    Tendsto (fun m => capLimit (rowSamples A m u)) atTop (𝓝 z) := by
  obtain ⟨T,hT,hz⟩ := h
  exact hz.congr' (hT.mono fun m hm => hm.limUnder_eq.symm)

end
end TargetReconstruction.UniformOrder
