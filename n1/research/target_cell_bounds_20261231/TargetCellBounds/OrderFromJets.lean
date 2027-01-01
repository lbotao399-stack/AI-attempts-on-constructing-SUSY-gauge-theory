import TargetCellBounds.TestJets

/-! A fixed derivative order on single positions gives the native product estimate. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {l : Fin k → Paper.Field} {s : Fin k → Orders} {D : Box k}
  {A : ArrayForm (Sites k)}

theorem order_from_jets
    (hb : ∀ᶠ m in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ u : Factors k, InBox u D →
        ‖A m n (Boundary.tensor u)‖ ≤ C * ∏ i, jets (s i) (u i)) :
    ProductOrder A D := by
  refine ⟨fun i => (s i).image (fun j => (0,j.2)),?_⟩
  filter_upwards [hb] with m hm
  obtain ⟨C,hC,hb⟩ := hm
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with n hn
  intro u hu
  exact hn u hu

theorem order_to_jets (hD : UniformOrder.Separated D) (ho : ProductOrder A D) :
    ∃ s : Fin k → Orders, ∀ᶠ m in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ u : Factors k, InBox u D →
        ‖A m n (Boundary.tensor u)‖ ≤ C * ∏ i, jets (s i) (u i) := by
  obtain ⟨s,hs⟩ := ho
  obtain ⟨L,hL,hl⟩ := box_gauges hD.compact s
  refine ⟨s,?_⟩
  filter_upwards [hs] with m hm
  obtain ⟨C,hC,h⟩ := hm
  refine ⟨C*L,mul_nonneg hC hL,?_⟩
  filter_upwards [h] with n hn
  intro u hu
  rw [mul_assoc]
  exact (hn u hu).trans (mul_le_mul_of_nonneg_left (hl u hu) hC)

end
end TargetReconstruction.Cells
