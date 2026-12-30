import GoT.Core
import WardDag.Model
import XuGap.EuclideanSite
import XuGap.GradientBasis
import XuGap.ShortRadial

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T9.** Short-distance expansions of the radial and gradient words with an exponentially small remainder.
Depends: N14, T4, `PairDictionary`. The primitive of `Y` has no number part, because it has boost weight 2.
SYM: `expansion`, `dim_top`, `dim_mono`. Rows 11, 12. -/
def Ward.RadialExists : Prop := ∀ T : Theory, Core T → ∀ (M : Model T) (Fr : Frame M)
  (Y : XuGap.SpecialTensor Fr.R), XuGap.ShortRadial Y M.s ∧
    ∀ x₀ : XuGap.UnitSphere₃, x₀.val 0 = 0 → XuGap.ShortGradient M.C (XuGap.halfSite x₀) M.s

end GoT
