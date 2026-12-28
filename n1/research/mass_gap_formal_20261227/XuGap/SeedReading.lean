import XuGap.AverageLocal
import XuGap.TimeChainRule

/-!
# A local reading with one fixed scale-independent cost

Start with any even self-adjoint contraction in the double cone.
A single dimensionless seed works for all radii and all such operators.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open Metric ContinuousLinearMap
variable {r : ℝ} (hr : 0 < r) (f : ShortSeed (1/16)) {A : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem JointSpectrum.average_contract (S : JointSpectrum H)
    (r : ℝ) (ha : ‖A‖ ≤ 1) : ‖S.average r A f.f‖ ≤ 1 :=
  (S.average_bound r A f.f).trans (by rw [f.norm,one_mul]; exact ha)

def ContinuumSector.seedReading (hl : EvenAt X.fields (localCone r) A)
    (ha : ‖A‖ ≤ 1) (hs : adjoint A = A) :
    LocalReading X.fields.susy X.fields.grade r (slopeCost f.f) where
  op := S.average r A f.f
  act := (X.chain hr A f.f).act 0
  agrees _ := rfl
  symmetric v w := S.average_hermitian r A _ hs f.real v w
  even := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext ((even_iff_observed.mp (X.average_local hr hl f)).2 v)
  contract v := (S.average r A f.f).le_of_opNorm_le (S.average_contract f r ha) v |>.trans_eq
    (one_mul _)
  derivative v := by
    rw [oddDiff_apply,(X.chain hr A f.f).diff,add_sub_cancel_left]
    exact diffTest_bound hr A f.f ha v
  smooth := (X.chain hr A f.f).bounded

#print axioms XuGap.JointSpectrum.average_contract

end XuGap
