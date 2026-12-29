import XuGap.ActualCommonRNTrueWordTotality
import XuGap.ActualOriginalWordRationalRoster

/-! The literal central completions are separable without encodability
of the complex field space. -/
noncomputable section
open Set TopologicalSpace Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

theorem gram_count (G : ℕ → ℕ → ℂ)
    (hH : ∀ i j, conj (G i j) = G j i)
    (hP : ∀ n : ℕ, ∀ a : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, conj (a i) * a j * G i j).re) :
    letI := actualGramFiberNorm G hH hP
    SeparableSpace (actualGramFiber G hH hP) := by
  letI := actualGramFiberNorm G hH hP
  letI := actualGramFiberInner G hH hP
  let v := actualGramFiberBasis G hH hP
  have hv : Dense (↑(Submodule.span ℂ (range v)) : Set (actualGramFiber G hH hP)) :=
    actualGramFiberTrueWords_dense G hH hP id (fun _ i => i)
      (fun _ i => Submodule.subset_span ⟨i,rfl⟩) (fun _ => tendsto_const_nhds)
  exact ⟨⟨range (actualRNWordExprEval v),countable_range _,actualRNWordExprEval_dense v hv⟩⟩

#print axioms XuGap.NativeSchwartz.gram_count
end XuGap.NativeSchwartz
