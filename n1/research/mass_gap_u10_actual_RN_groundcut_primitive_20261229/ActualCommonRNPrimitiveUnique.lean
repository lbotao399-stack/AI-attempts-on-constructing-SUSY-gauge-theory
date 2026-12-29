import XuGap.ActualCommonRNPrimitivePair
noncomputable section
open Set UniformSpace
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)

def actualGramFiberWordLinear:
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    (ℕ→₀ℂ)→ₗ[ℂ]actualGramFiber G hH hP:=by
  letI:=actualGramSeminorm G hH hP
  letI:=actualGramPreInner G hH hP
  exact (Completion.toComplL (𝕜:=ℂ) (E:=SeparationQuotient (ℕ→₀ℂ))).toLinearMap.comp
    (SeparationQuotient.mkCLM ℂ (ℕ→₀ℂ)).toLinearMap

theorem actualGramFiberWordLinear_apply (a:ℕ→₀ℂ):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    actualGramFiberWordLinear G hH hP a = actualGramFiberWord G hH hP a:=rfl

theorem actualGramFiber_boundedUnique:
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    ∀ T R:actualGramFiber G hH hP→L[ℂ]actualGramFiber G hH hP,
      (∀ i,T (actualGramFiberBasis G hH hP i)=R (actualGramFiberBasis G hH hP i))→T=R:=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  intro T R h
  have hd:=actualGramFiber_dense G hH hP
  apply ContinuousLinearMap.ext
  intro v
  refine hd.induction_on v (isClosed_eq T.continuous R.continuous) ?_
  intro a
  rw [←actualGramFiberWordLinear_apply]
  have hl:(T.toLinearMap.comp (actualGramFiberWordLinear G hH hP))=
      (R.toLinearMap.comp (actualGramFiberWordLinear G hH hP)):=by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext
    intro c
    change T (actualGramFiberWordLinear G hH hP (Finsupp.single i c))=R (actualGramFiberWordLinear G hH hP (Finsupp.single i c))
    rw [←Finsupp.smul_single_one]
    simp only [map_smul]
    exact congrArg (fun z=>c•z) (h i)
  exact congrArg (fun f:(ℕ→₀ℂ)→ₗ[ℂ]actualGramFiber G hH hP=>f a) hl

#print axioms XuGap.actualGramFiberWordLinear
#print axioms XuGap.actualGramFiber_boundedUnique
end XuGap
