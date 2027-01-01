import TargetCellBounds.ScaleData

/-! Record the limits with one product estimate, uniform over the large periods. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : UniformOrder.Path c N a β Z} {D : Box k}

def BoundedRows (A : ArrayForm (Sites k)) (D : Box k) : Prop :=
  ∃ (L : ℝ) (s : Fin k → Orders), 0 ≤ L ∧ ∀ᶠ m in atTop, ∀ u : Factors k,
    InBox u D → Disk (rowSamples A m u) (L * ∏ i, gauge (s i) (u i))

def BoundedProducts (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (D : Box k), UniformOrder.Separated D →
    BoundedRows (latticeForm c N a β Z l) D

theorem vanishing_rows (P : UniformOrder.Path c N a β Z) (h : UniformOrder.Separated D)
    (he : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ u : Factors k,
      physicalWord (P.cell m n) c l (fun i => u i) = 0) :
    BoundedRows (latticeForm c N a β Z l) D := by
  refine ⟨0,fun _ => ∅,le_rfl,?_⟩
  filter_upwards [he,P.box_images h] with m hm hn
  intro u hu
  refine ⟨0,tendsto_const_nhds.congr' ?_,by simp⟩
  filter_upwards [hm,hn] with n ht hw
  exact (ht u).symm.trans (hw u hu l)

theorem vacuum_rows (P : UniformOrder.Path c N a β Z) (l : Fin 0 → Paper.Field)
    {D : Box 0} (h : UniformOrder.Separated D) :
    BoundedRows (latticeForm c N a β Z l) D := by
  refine ⟨1,fun _ => ∅,zero_le_one,?_⟩
  filter_upwards [P.box_images h] with m hm
  intro u hu
  refine ⟨1,tendsto_const_nhds.congr' ?_,by simp⟩
  filter_upwards [hm] with n hn
  exact (empty_word _ P.cutoff _ _).symm.trans (hn u hu l)

end
end TargetReconstruction.Cells
