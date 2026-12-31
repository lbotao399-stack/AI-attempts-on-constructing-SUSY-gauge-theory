import ChargeLimit.Mass
import ChargeLimit.Cells

/-! The local cell has unit spacetime integral with the volume in Paper.Target. -/
noncomputable section
open MeasureTheory
namespace ChargeLimit.Physical.Cells

theorem tile_integral (h : Profile) : (∫ x, tile h x) = 1 := by
  simp only [tile_apply,integral_complex_ofReal]
  exact (congrArg Complex.ofReal (Grid.normalized h.factors.integral)).trans Complex.ofReal_one

theorem real_tile (h : Profile) : mirror (tile h) = tile h := by
  ext x
  simp

end ChargeLimit.Physical.Cells
