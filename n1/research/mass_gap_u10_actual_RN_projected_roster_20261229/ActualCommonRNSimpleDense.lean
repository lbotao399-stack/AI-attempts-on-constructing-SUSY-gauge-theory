import XuGap.ActualCommonRNSimpleSection
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H)

/-- Actual simple section image on the common spectral center measure,
using finite original word combinations on each disjoint measurable cell. -/
def ActualRNSimpleRange:Set H:=
  {v|∃ (m n:ℕ) (A:Fin m→Set Λ) (c:Fin m→Fin n→ℂ),
    (∀ i,MeasurableSet (A i)) ∧
    Pairwise (fun i j=>Disjoint (A i) (A j)) ∧
    v=actualRNSimpleVector p w A c}

include P in
theorem actualRNSimpleRange_contains (a:ℕ→₀ℂ):
    Finsupp.linearCombination ℂ w a∈ActualRNSimpleRange p w:=by
  classical
  let n:=a.support.sup id+1
  have hs:a.support⊆Finset.range n:=by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  refine ⟨1,n,(fun _=>univ),(fun _ j=>a j),fun _=>MeasurableSet.univ,?_,?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · unfold actualRNSimpleVector
    simp only [Fin.sum_univ_one,P.one,ContinuousLinearMap.one_apply,Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset a hs (fun (i:ℕ) (z:ℂ)=>z•w i) (fun i _=>zero_smul ℂ (w i))]
    exact (Fin.sum_univ_eq_sum_range (fun j=>a j•w j) n).symm

include P in
/-- Actual simple sections have dense image in the original H,
from the true original word roster. This is the onto ingredient
for the isometry after simple-section Hilbert completion. -/
theorem actualRNSimpleRange_dense
    (hDense:Dense (↑(Submodule.span ℂ (range w)):Set H)):
    Dense (ActualRNSimpleRange p w):=by
  apply hDense.mono
  rw [←Finsupp.range_linearCombination]
  rintro _ ⟨a,rfl⟩
  exact actualRNSimpleRange_contains p P w a

#print axioms XuGap.actualRNSimpleRange_contains
#print axioms XuGap.actualRNSimpleRange_dense
end XuGap
