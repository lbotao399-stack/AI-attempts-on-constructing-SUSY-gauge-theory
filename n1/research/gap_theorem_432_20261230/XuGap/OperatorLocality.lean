import XuGap.ContinuumDomain
import XuGap.SmoothTwist
import XuGap.SpinCharge

/-!
# The graded locality and Ward hypotheses on generating fields

Ordinary locality of even bounded observations is expressed against
closed generators. The odd Ward identity is required on compact
field smears only. Its range can include a finite linear combination
of local smears, including smearings by differentiated tests.
-/

noncomputable section

open Set

open scoped InnerProductSpace

namespace XuGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {R : UnitResolution H} {F : ContinuumFields R ι}

def WardLocality (F : ContinuumFields R ι) : Prop :=
  ∀ (z : ℂ) (V : Set Momentum) (i : ι) (f : SpaceTest),
    HasCompactSupport (⇑f : Momentum → ℂ) → tsupport f ⊆ V →
    gradedDiff (F.susy.spin z) (F.smear i f).act (F.parity i) ∈
      Submodule.span ℂ (CoreField.act '' F.fields V)

variable {O V : Set Momentum} {X Y : H →L[ℂ] H} {a : Module.End ℂ R.smooth}

end XuGap
