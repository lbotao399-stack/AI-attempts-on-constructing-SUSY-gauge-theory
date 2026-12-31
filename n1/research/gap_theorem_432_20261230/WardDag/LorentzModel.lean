import GoT.Core
import WardDag.Pins

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T3b.** The Lorentz action. Depends: T1, T3a, `CalculusLaws`, `EnergyDense`. SYM: `covariance`. Row 1. -/
def Ward.LorentzModel : Prop := ∀ T : Theory, Core T → ∀ b : Base T, ∃ A : XuGap.LorentzAction b.J SL2, ActionPins b A

end GoT
