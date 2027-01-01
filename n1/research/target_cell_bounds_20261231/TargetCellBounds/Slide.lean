import TargetCellBounds.CenterBox
import TargetCellBounds.JetWeight

/-! A whole-period translation moves the support of the test into one enlarged fundamental cube. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

def windingVector (d : ℝ) (n : Winding) : Space :=
  WithLp.toLp 2 fun μ => d * n μ

def slide (d : ℝ) (n : Winding) (f : TestSpace Space) :=
  SchwartzMap.compSubConstCLM ℂ (-windingVector d n) f

theorem slide_apply (d : ℝ) (n : Winding) (f : TestSpace Space) (y : Space) :
    slide d n f y = f (moveBy d n y) := by
  rw [slide,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add]
  rfl

theorem slide_in {d : ℝ} (hd : 0 < d) {x : Space} {B : ℝ}
    {f : TestSpace Space} (hf : f ∈ testsOn (boxAt x B)) :
    ∃ n : Winding, slide d n f ∈ testsOn (cube (d+B)) := by
  obtain ⟨n,hn⟩ := center_mod hd x
  refine ⟨n,closure_minimal ?_ (cube_closed _)⟩
  intro y hy μ
  have he : moveBy d n y ∈ tsupport f := by
    apply subset_tsupport
    rw [Function.mem_support] at hy ⊢
    rwa [slide_apply] at hy
  have hh := hf he μ
  change |y μ + d * n μ - x μ| ≤ B at hh
  obtain ⟨h₁,h₂⟩ := hn μ
  rw [abs_le] at hh ⊢
  constructor <;> linarith

end
end TargetReconstruction.Cells
