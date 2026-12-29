import XuGap.ActualSelectedSameFiber
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
variable {I W L:Type} [MeasurableSpace I]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  (μ:Measure I)
  (H:I→Type) [∀ l,NormedAddCommGroup (H l)] [∀ l,InnerProductSpace ℂ (H l)]
  [∀ l,CompleteSpace (H l)]
  (S:∀ l,JointSpectrum (H l))
  (F:∀ l,ContinuumFields (S l).resolution (Bool×W))
  (A:∀ l,LorentzAction (S l) L)
  (a:L→*Module.End ℂ W) (z:L)
/-- Actual pure selected source and a genuinely positive-measure
physical chiral event on the SAME original center can be intersected.
The AE odd-state result is critical; two separate merely positive
measure physical subsets would not suffice. -/
theorem actualSelectFiberPositiveSameMeasure
    (hGood:∀ᵐ l ∂μ,ActualSelectedFiberSource (F l) (A l) a z)
    (P:I→Prop) (hP:μ {l|P l}≠0):
    ∃ l,∃ Zl:ContinuumSector (S l) L (Bool×W),
      Zl.fields=F l ∧ Zl.action=A l ∧ P l ∧
      (∃ w:(S l).resolution.smooth,w≠0∧Zl.fields.grade.core w=-w) ∧
      (∀ X:H l→L[ℂ]H l,GraphComm (S l).resolution.dense (Zl.fields.fields univ) X→
          ∃ c:ℂ,X=c•1):=by
  have he:∃ l,P l∧ActualSelectedFiberSource (F l) (A l) a z:=by
    by_contra! hn
    have hNull:∀ᵐ l ∂μ,¬P l:=hGood.mono (fun l hl hP'=>hn l hP' hl)
    apply hP
    simpa only [ae_iff,not_not] using hNull
  obtain ⟨l,hlP,hl⟩:=he
  exact ⟨l,hl.sector,hl.sameFields,hl.sameAction,hlP,hl.oddState,hl.pure⟩
#print axioms actualSelectFiberPositiveSameMeasure
end XuGap
