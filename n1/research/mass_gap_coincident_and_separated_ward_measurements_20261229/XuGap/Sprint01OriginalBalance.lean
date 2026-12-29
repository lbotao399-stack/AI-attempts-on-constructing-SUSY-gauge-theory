import XuGap.Sprint01FiniteMassSpan

/-!
# Physical Ward contacts at fixed cutoff with no mass regularity gate

The finite original mass polynomial and Haar invariance give both
zero integrals. The remaining differentiability and domination input
concerns the gauge path only.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Filter Topology Finset
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

attribute [local instance] slot_nonzero
variable {n k : ℕ} [NeZero n]

theorem fieldSpan (f : Fin k → Test (Slot n)) :
    MassSpan (fun m (U : Config n) => fieldWord U m k f) := by
  have hn := NeZero.ne (slotCount n)
  unfold fieldWord orderedWord
  simp only [dif_neg hn]
  split_ifs
  · simp only [div_eq_mul_inv, orderedMatrix, massAffine, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    apply MassSpan.mul _ (MassSpan.const _)
    apply MassSpan.sumFinite
    intro π
    apply MassSpan.mul (MassSpan.const _)
    apply MassSpan.prodFinite
    intro j
    apply MassSpan.add (MassSpan.const _)
    exact MassSpan.simple _ _
  · exact MassSpan.const _

namespace Source
variable {r : XuGap.ActualU1FiniteRegulator} (a : Source r)

theorem orderedSpan : MassSpan a.ordered := by
  unfold ordered orderedInsertion contract
  apply MassSpan.add
  · exact (MassSpan.const _).mul (fieldSpan _)
  apply MassSpan.mul (MassSpan.scalar _)
  apply MassSpan.mul (MassSpan.const _)
  apply MassSpan.sumFinite
  intro k
  apply MassSpan.sumFinite
  intro j
  exact (MassSpan.const _).mul (fieldSpan _)

theorem originalZeros {ν : Fin 4} {v : ℝ → SU2} (h : a.Flow ν v) :
    (∫ U, a.ordered 0 U ∂linkMeasure r.geometry.n) = 0 ∧
    (∫ U, a.orderedPrime U ∂linkMeasure r.geometry.n) = 0 := by
  have hi := a.integratedFlow h
  have hd (U : r.gaugeConfig) : HasDerivAt (fun m => a.ordered m U) (a.orderedPrime U) 0 :=
    (a.orderedJet U).2.differentiableAt.hasDerivAt
  exact ⟨hi.self_of_nhds.2, (a.orderedSpan.integralDerivative hi hd).2⟩

theorem originalBalance {ν : Fin 4} {v : ℝ → SU2} (h : a.Flow ν v) (hf : a.FiniteReads) :
    let x := a.read false
    let dx := a.read true
    dx.F - dx.Q + dx.R = (-2*x.Q + x.R) + (x.S - dx.S) ∧
    -dx.F + dx.Q - dx.R = (2*x.Q + (-x.R)) - (x.S - dx.S) :=
  a.physicalWard hf (a.originalZeros h).1 (a.originalZeros h).2

end Source
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.fieldSpan
#print axioms XuGap.Sprint01.Source.orderedSpan
#print axioms XuGap.Sprint01.Source.originalZeros
#print axioms XuGap.Sprint01.Source.originalBalance
