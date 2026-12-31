import ActualOldReverseCompleteRawRecordConstructor432
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact original auxiliary repair aggregate as measurable
function of the retained frozen Haar read (at fixed actual
site/bond/tree tag). The local callback is the real actual
one Used selected coefficient and physical B including
moving-U likelihood. Joint measurability comes from the
registered physical chart/guard/row/coefficients. The
two actual nested Haar/priority integrals and finite
correlated colour/mark sums are the literal ones already
in repairAuxRead. Source-only. -/
namespace XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
open XuGap.ActualSU2HaarU01 (haar)
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualRepairInstructionJoint948
noncomputable section
variable {C Aux G X I:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
  [Fintype G][Fintype X][Fintype I]

/-- Same actual complete local auxiliary observer as a
function of genuine retained frozen group coordinates. The
finite correlation weights are fixed original probabilities,
not varied with numerical output. -/
theorem actualOldReverseRepairAggregateMeasurable432
    (len:C→ℕ)
    (F:(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (hF:∀c a,Measurable (fun z:((I→SU2)×(X→SU2))×(X→ℝ)=>
      F z.1.1 c a z.1.2 z.2)):
    Measurable (fun V:I→SU2=>repairAuxRead len (F V)):=by
  have hp:∀c a,Measurable (fun z:(I→SU2)×(X→SU2)=>
      ∫ t:X→ℝ,F z.1 c a z.2 t ∂(Measure.pi fun _ :X=>priorities)):=by
    intro c a
    exact (hF c a).integral_prod_right
  have hg:∀c a,Measurable (fun V:I→SU2=>
      ∫ g:X→SU2,∫ t:X→ℝ,F V c a g t
        ∂(Measure.pi fun _ :X=>priorities)
        ∂(Measure.pi fun _ :X=>haar)):=by
    intro c a
    exact (hp c a).integral_prod_right
  unfold repairAuxRead
  apply Finset.measurable_sum
  intro c _
  apply Finset.measurable_sum
  intro a _
  exact ((hg c a).mul measurable_const).mul measurable_const

end
end XuGap.ActualCompleteRepairTreeLiftSeamSource
