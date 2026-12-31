import TargetProductAtlas.CapsWeight

/-! The uniform bound on inner limits extends to the finite span of product cutoffs. -/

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

theorem DiskWeight.sub (hu : DiskWeight c N a β Z l u) (hv : DiskWeight c N a β Z l v) :
    DiskWeight c N a β Z l (u-v) := by
  obtain ⟨A,p,hA,ha⟩ := hu
  obtain ⟨B,q,hB,hb⟩ := hv
  refine ⟨A+B,max p q,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with m hm hn
  intro ξ
  simp only [response_sub]
  exact sub_disk hA hB ξ (hm ξ) (hn ξ)

theorem built_disk (B : BoundedProducts c N a β Z) (l : Fin k → Paper.Field) (hb : Built b) :
    DiskWeight c N a β Z l b := by
  induction hb with
  | zero =>
    refine ⟨0,0,le_rfl,Eventually.of_forall (fun _ _ => ⟨0,?_,by simp⟩)⟩
    simp only [response,latticeCorrelation,zero_apply,zero_mul,mul_zero,
      Finset.sum_const_zero]
    exact tendsto_const_nhds
  | atom u hu =>
    obtain ⟨D,hd,hi⟩ := hu
    exact factor_disk hd hi (B k l D hd)
  | sub _ _ h₁ h₂ => exact h₁.sub h₂

end
end TargetReconstruction.UniformOrder
