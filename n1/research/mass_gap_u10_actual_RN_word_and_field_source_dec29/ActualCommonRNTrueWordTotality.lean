import XuGap.ActualCommonRNPrimitiveUnique
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)

/-- Dense actual original word rows suffice, even though the RN
fundamental roster contains extra cut and bounded-operator images. -/
theorem actualGramFiberTrueWords_dense (e:ℕ→ℕ) (a:ℕ→ℕ→ℕ):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    (∀ n i,actualGramFiberBasis G hH hP (a n i)∈
      Submodule.span ℂ (range (fun n=>actualGramFiberBasis G hH hP (e n))))→
    (∀ i,Tendsto (fun n=>actualGramFiberBasis G hH hP (a n i)) atTop (𝓝 (actualGramFiberBasis G hH hP i)))→
    Dense (↑(Submodule.span ℂ (range (fun n=>actualGramFiberBasis G hH hP (e n)))):Set (actualGramFiber G hH hP)):=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  intro ha hlim
  let M:=Submodule.span ℂ (range (fun n=>actualGramFiberBasis G hH hP (e n)))
  let D:=M.topologicalClosure
  have hB:∀ i,actualGramFiberBasis G hH hP i∈D:=by
    intro i
    exact mem_closure_of_tendsto (hlim i) (Eventually.of_forall fun n=>ha n i)
  have hF:∀ a:ℕ→₀ℂ,actualGramFiberWord G hH hP a∈D:=by
    intro a
    rw [←actualGramFiberWordLinear_apply]
    induction a using Finsupp.induction_linear with
    | zero=>rw [map_zero]; exact D.zero_mem
    | add a b ha hb=>rw [map_add];exact D.add_mem ha hb
    | single i c=>
      rw [←Finsupp.smul_single_one,map_smul]
      exact D.smul_mem c (hB i)
  intro v
  change v∈D
  exact (actualGramFiber_dense G hH hP).induction_on v M.isClosed_topologicalClosure hF

#print axioms XuGap.actualGramFiberTrueWords_dense
end XuGap
