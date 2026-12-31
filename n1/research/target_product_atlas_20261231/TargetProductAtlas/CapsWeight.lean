import TargetProductAtlas.RowsNear

/-! The period-uniform product bound controls the limits at every frequency without identifying the limiting functions. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}



def DiskWeight (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (l : Fin k → Paper.Field) (b : TestSpace (Sites k)) : Prop :=
  ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ᶠ m in atTop,
    ∀ ξ, Disk (fun n => response c N a β Z l m n b ξ) (C * weight q ξ)

theorem factor_disk {D : Box k} {b : Factors k} (hd : Separated D) (hb : InBox b D)
    (B : BoundedRows (latticeForm c N a β Z l) D) : DiskWeight c N a β Z l (Boundary.tensor b) := by
  obtain ⟨C,s,hC,H⟩ := B
  obtain ⟨r,gr,hr,hu⟩ := common_factor (modulated_growth hd hb) s
    (r := fun _ => 1) (fun _ => one_pos)
  obtain ⟨L,q,hL,hq⟩ := (gr.pow (fun ξ => (hr ξ).le) k).mul (grows_const C) (fun _ => hC)
  refine ⟨L,q,hL,?_⟩
  filter_upwards [H] with m hm
  intro ξ
  simp only [response_tensor hd hb]
  have hi := unit_scale hd (modulated_box hd hb ξ) (hr ξ)
  obtain ⟨z,hz,hz'⟩ := hm _ hi
  have he : ∏ i, gauge (s i) (((r ξ:ℂ)⁻¹ • modulated hd hb ξ) i) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => apply_nonneg _ _) (fun i _ => (hu ξ i).le)
  have hx := disk_up (hr ξ) (m := m) (A := latticeForm c N a β Z l)
    (u := modulated hd hb ξ)
    (show Disk _ C from ⟨z,hz,hz'.trans (mul_le_of_le_one_right hC he)⟩)
  obtain ⟨w,hw,hw'⟩ := hx
  exact ⟨w,hw,hw'.trans (hq ξ)⟩

end
end TargetReconstruction.UniformOrder
