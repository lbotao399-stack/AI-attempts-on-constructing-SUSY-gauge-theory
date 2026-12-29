import XuGap.ActualCommonRNSpectralChosenMeasure
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H) (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ)
  (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
  (valid:∀ l,ActualRNClosureChoice p P w B r hMem l→Prop)
/-- Select from the common actual closure points satisfying ALL supplied
physical read constraints, not merely from arbitrary spectral records.
The choice may be made on any common conull set; actual read identities
ensure scalar kernel measurability irrespective of null representatives. -/
def actualRNChoiceFamily (l:Λ):Option (ActualRNClosureChoice p P w B r hMem l):=by
  classical
  exact if h:∃ d,valid l d then some (Classical.choose h) else none

theorem actualRNChoiceFamily_valid (l:Λ) (d:ActualRNClosureChoice p P w B r hMem l)
    (h:actualRNChoiceFamily p P w B r hMem valid l=some d):valid l d:=by
  classical
  unfold actualRNChoiceFamily at h
  split_ifs at h with he
  · injection h with hd
    rw [←hd]
    exact Classical.choose_spec he

theorem actualRNChoiceFamily_some_ae
    (hValid:∀ᵐ l ∂actualCommonCenterMeasure p P,∃ d,valid l d):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,(actualRNChoiceFamily p P w B r hMem valid l).isSome:=by
  classical
  filter_upwards [hValid] with l h
  simp [actualRNChoiceFamily,h]
#print axioms XuGap.actualRNChoiceFamily_valid
#print axioms XuGap.actualRNChoiceFamily_some_ae
end XuGap
