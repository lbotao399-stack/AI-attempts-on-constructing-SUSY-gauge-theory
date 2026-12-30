import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT
open Ward

/-- **T5.** Lorentz maps and parity act on upstream's labels, boosts have real weights, the tests are real and
every field name is a label.
Depends: `RotationCovariance`, `VacuumValue` (proved). SYM: `field_lor`, `charge_lor`, `R_vector`, `rot_poly`, `rot_dim`,
`dim_finite`, `dim_top`. Rows 4, 15, 18. -/
def Ward.FrameExists : Prop := ∀ T : Theory, Core T → ∀ M : Model T,
  (∃ Fr : Frame M, Fr.R.Weights) ∧ M.C.realTests ∧ XuGap.NativeSchwartz.pointLabels M.C

end GoT
