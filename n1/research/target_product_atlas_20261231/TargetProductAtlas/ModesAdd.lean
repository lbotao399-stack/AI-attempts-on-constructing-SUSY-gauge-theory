import TargetProductAtlas.BuiltDisk
import TargetProductAtlas.ProductConvergence

/-! Take differences of two limiting Fourier readings along the same outer subsequence. -/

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

theorem ModeLimit.sub (hu : ModeLimit c N a β Z g l u) (hv : ModeLimit c N a β Z g l v)
    (bu : DiskWeight c N a β Z l u) (bv : DiskWeight c N a β Z l v) (hg : StrictMono g) :
    ModeLimit c N a β Z g l (u-v) := by
  obtain ⟨_,_,_,ha⟩ := bu
  obtain ⟨_,_,_,hb⟩ := bv
  intro ξ
  obtain ⟨x,hx⟩ := hu ξ
  obtain ⟨y,hy⟩ := hv ξ
  refine ⟨x-y,(hx.sub hy).congr' ?_⟩
  filter_upwards [hg.tendsto_atTop.eventually ha,hg.tendsto_atTop.eventually hb] with m hm hn
  simp only [response_sub]
  exact (((hm ξ).cap.1.sub (hn ξ).cap.1).limUnder_eq).symm

theorem built_limit (hg : StrictMono g) (H : AllCaps c N a β Z g)
    (B : BoundedProducts c N a β Z) (l : Fin k → Paper.Field)
    (hb : Built b) : ModeLimit c N a β Z g l b := by
  induction hb with
  | zero => exact empty_mode
  | atom u hu => exact atom_limit H l hu
  | sub ha hb h₁ h₂ => exact h₁.sub h₂ (built_disk B l ha) (built_disk B l hb) hg

end
end TargetReconstruction.UniformOrder
