import TargetProductAtlas.JointSelection
import TargetProductAtlas.SupportSpace
import TargetProductAtlas.PairingValue

/-! A compatible family of continuous linear functionals on all compact ordered supports. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {K : Set (Sites k)} {g : ℕ → ℕ}

def CompactDistributions (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (g : ℕ → ℕ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∃ T : supportModule K →L[ℂ] ℂ, ∀ f,
      T f = pairingValue (latticeForm c N a β Z l) g f.val ∧
      ∃ S : ℕ → ℂ,
        (∀ᶠ m in atTop, Tendsto (fun n =>
          latticeForm c N a β Z l m n f.val) atTop (𝓝 (S m))) ∧
        Tendsto (fun i => S (g i)) atTop (𝓝 (T f))

theorem overlap_pairing {A : ArrayForm (Sites k)} {K J : Set (Sites k)}
    {T : supportModule K →L[ℂ] ℂ} {U : supportModule J →L[ℂ] ℂ}
    (hT : ∀ f, T f = pairingValue A g f.val) (hU : ∀ f, U f = pairingValue A g f.val)
    (f : TestSpace (Sites k)) (hf : f ∈ testsOn K) (hf' : f ∈ testsOn J) :
    T ⟨f,hf⟩ = U ⟨f,hf'⟩ := by
  rw [hT,hU]

end
end TargetReconstruction.UniformOrder
