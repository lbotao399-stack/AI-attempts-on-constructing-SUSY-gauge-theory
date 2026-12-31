import GoT.Core
import WardDag.Pins

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T3d.** The two parts form a sector. Depends: `FieldTranslation`, `RotationCovariance`. SYM: `field_lor`,
cyclic and unique vacuum, `charge_lor` at `-1`. Row 2. -/
def Ward.SectorModel : Prop := ∀ T : Theory, Core T → ∀ (b : Base T) (A : XuGap.LorentzAction b.J SL2)
  (Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T)), ActionPins b A → FieldPins b Φ →
  ∃ Z : XuGap.ContinuumSector b.J SL2 (Bool × Lab T), Z.fields = Φ ∧ Z.action = A

end GoT
