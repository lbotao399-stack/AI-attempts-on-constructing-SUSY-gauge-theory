import TargetCellBounds.CommonBoard
import TargetCellBounds.CapData

/-! Fixed-period convergence and a coarse comparison suffice for uniform outer bounds on centered fine-law tests. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : UniformOrder.Path c N a β Z} {D : Box k}


theorem Compared.bounded (h : Compared P l D) (hD : UniformOrder.Separated D)
    (hc : CutoffLimits c N a β Z) : BoundedRows (latticeForm c N a β Z l) D := by
  obtain ⟨b,hb,hp⟩ := can_place hD.compact
  obtain ⟨C,E,s,hC,hR,ht⟩ := h b hb
  refine ⟨(E*C)^k,fun i => (s i).image (fun j => (0,j.2)),
    pow_nonneg (zero_le_one.trans hR) _,?_⟩
  filter_upwards [hc k l _ (isCompact_univ_pi hD.compact) hD.ordered,
    ht,P.box_images hD] with m hm hn he
  intro u hu
  obtain ⟨z,hz⟩ := hm _ (hu.on_rectangle hD)
  exact ⟨z,hz,hn.control hp hC hR u hu (hz.congr' (he.mono fun n h' => (h' u hu l).symm))⟩

theorem EvenComparison.bounded (h : EvenComparison P) (hs : CenteredRows N c)
    (hc : CutoffLimits c N a β Z) : BoundedProducts c N a β Z := by
  intro k l D hD
  rcases k with _ | (_ | k)
  · exact vacuum_rows P l hD
  · exact vanishing_rows P hD (hs.mono fun _ hm => hm.mono fun _ hn _ =>
      physical_single _ P.cutoff hn _ _)
  by_cases hw : wordSign l = 1
  · exact (h _ (by omega) l hw D hD).bounded hD hc
  · exact vanishing_rows P hD (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ =>
      odd_physical _ c l hw _)

end
end TargetReconstruction.Cells
