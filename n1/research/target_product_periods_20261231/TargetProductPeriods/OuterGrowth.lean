import TargetProductPeriods.CommonRows
import TargetProductPeriods.RowMode

/-! Bound the inner limits on an entire family, with one threshold for all frequencies. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem outer_growth {E : Type} [NormedAddCommGroup E]
    (h : Separated D) (P : ∀ u, InBox u D → ∃ z, ReadsTo A u z)
    (ho : ProductOrder A D) (u : E → Factors k) (hi : ∀ ξ, InBox (u ξ) D)
    (hg : ∀ i s, Grows (fun ξ => gauge s (u ξ i))) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ ξ,
      Disk (rowSamples A m (u ξ)) (C * weight q ξ) := by
  obtain ⟨C,s,r,hC,hr,H⟩ := common_rows h P ho
  obtain ⟨a,ga,ha,hunit⟩ := common_factor hg s hr
  obtain ⟨L,q,hL,hq⟩ := (ga.pow (fun ξ => (ha ξ).le) k).mul (grows_const C) (fun _ => hC)
  refine ⟨L,q,hL,?_⟩
  filter_upwards [H] with m hm
  intro ξ
  obtain ⟨z,hz,hb⟩ := disk_up (ha ξ) (hm _ (unit_scale h (hi ξ) (ha ξ)) (hunit ξ))
  exact ⟨z,hz,hb.trans (hq ξ)⟩

end
end TargetReconstruction.UniformOrder
