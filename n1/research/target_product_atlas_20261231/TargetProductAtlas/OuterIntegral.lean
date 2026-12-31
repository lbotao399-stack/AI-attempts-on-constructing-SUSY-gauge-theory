import TargetProductAtlas.ProductConvergence
import TargetProductAtlas.CapIntegral

/-! Fourier inversion gives convergence on joint tests after cutoff removal and volume selection. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {b u v : TestSpace (Sites k)} {K : Set (Sites k)} {g : ℕ → ℕ}

def HasPairing (A : ArrayForm (Sites k)) (g : ℕ → ℕ) (f : TestSpace (Sites k)) : Prop :=
  ∃ (S : ℕ → ℂ) (z : ℂ), (∀ᶠ m in atTop, Tendsto (fun n => A m n f) atTop (𝓝 (S m))) ∧
    Tendsto (fun m => S (g m)) atTop (𝓝 z)

theorem mode_pairing (hg : StrictMono g) (hp : ModeLimit c N a β Z g l b)
    (p : RowWeight c N a β Z l b) (q : DiskWeight c N a β Z l b) (hw : ∀ y ∈ K, b y = 1)
    {f : TestSpace (Sites k)} (hf : f ∈ testsOn K) :
    HasPairing (latticeForm c N a β Z l) g f := by
  have hi := before_limit p q hw hf
  choose Y hY using hp
  let t := transformed (chart (Sites k)) f
  let M := modesAt c N a β Z l b
  let S := fun m => ∫ ξ, M m ξ * t ξ
  refine ⟨S,∫ ξ, Y ξ * t ξ,hi.mono fun m hm => hm.2,?_⟩
  obtain ⟨C,r,_,H⟩ := q
  apply response_limit (L := fun m => M (g m)) (B := C) (p := r)
    (Eventually.of_forall hY) (hg.tendsto_atTop.eventually (hi.mono fun _ h => h.1)) _ t
  filter_upwards [hg.tendsto_atTop.eventually H] with m hm
  exact Eventually.of_forall fun ξ => (hm ξ).cap.2

end
end TargetReconstruction.UniformOrder
