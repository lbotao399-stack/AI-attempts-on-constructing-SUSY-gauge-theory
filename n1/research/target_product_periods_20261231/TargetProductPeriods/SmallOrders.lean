import TargetProductPeriods.RawData
import TargetProductPeriods.BoxImages

/-! Zero and constant readings give exact order estimates for the exceptional words. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {D : Box k} {u : Factors k} {P : Path c N a β Z}

theorem vanishing_order (P : Path c N a β Z) (h : Separated D)
    (H : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ u : Factors k,
      physicalWord (P.cell m n) c l (fun i => u i) = 0) :
    ProductOrder (latticeForm c N a β Z l) D := by
  refine ⟨fun _ => ∅,?_⟩
  filter_upwards [H,P.box_images h] with m hm he
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [hm,he] with n hn h'
  intro u hu
  rw [← h' u hu l,hn,norm_zero,zero_mul]

theorem empty_order (P : Path c N a β Z) {D : Box 0} (h : Separated D)
    (l : Fin 0 → Paper.Field) : ProductOrder (latticeForm c N a β Z l) D := by
  refine ⟨fun _ => ∅,?_⟩
  filter_upwards [P.box_images h] with m hm
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [hm] with n hn
  intro u hu
  rw [← hn u hu l,empty_word _ P.cutoff,norm_one]
  simp

theorem error_of_exact (P : Path c N a β Z) (hu : Cuts u) (z : ℂ)
    (H : ∀ᶠ m in atTop, ∀ᶠ n in atTop, physicalWord (P.cell m n) c l (fun i => u i) = z) :
    Close (latticeForm c N a β Z l) (Boundary.tensor u) z := by
  obtain ⟨D,h,hi⟩ := hu
  intro ε hε
  filter_upwards [H,P.box_images h] with m hm he
  filter_upwards [hm,he] with n hn h'
  rw [← h' u hi l,hn,sub_self,norm_zero]
  exact hε

end
end TargetReconstruction.UniformOrder
