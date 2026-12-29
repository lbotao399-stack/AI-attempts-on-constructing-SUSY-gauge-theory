import XuGap.ActualCommonRNPrimitiveExtend
noncomputable section
open Set UniformSpace
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)
  (r:ℕ→ℕ) (C:ℝ) (hC:0≤C)
  (hB:∀ a:ℕ→₀ℂ,(actualFreeGramPair G (Finsupp.mapDomain r a) (Finsupp.mapDomain r a)).re≤
    C^2*(actualFreeGramPair G a a).re)

theorem actualGramFiberPrimitive_word (a:ℕ→₀ℂ):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    actualGramFiberPrimitive G hH hP r C hC hB (actualGramFiberWord G hH hP a)=
      actualGramFiberWord G hH hP (Finsupp.mapDomain r a):=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  letI:=actualGramSeminorm G hH hP
  letI:=actualGramPreInner G hH hP
  let Q:=SeparationQuotient (ℕ→₀ℂ)
  let T:(ℕ→₀ℂ)→L[ℂ](ℕ→₀ℂ):=
    (Finsupp.lmapDomain ℂ ℂ r).mkContinuous C (actualPrimitiveFree_bound G hH hP r C hC hB)
  let R:(ℕ→₀ℂ)→L[ℂ]Q:=(SeparationQuotient.mkCLM ℂ (ℕ→₀ℂ)).comp T
  let Rq:Q→L[ℂ]Q:=SeparationQuotient.liftCLM R (fun x y h=>(h.map R.continuous).eq)
  let Fq:Q→L[ℂ]Completion Q:=(Completion.toComplL).comp Rq
  let e:Q→L[ℂ]Completion Q:=Completion.toComplL
  have hd:DenseRange e:=Completion.denseRange_coe
  have he:IsUniformInducing e:=Completion.isUniformInducing_coe Q
  change (Fq.extend e hd he) (e (SeparationQuotient.mk a))=
    e (SeparationQuotient.mk (Finsupp.mapDomain r a))
  rw [ContinuousLinearMap.extend_eq]
  rfl

theorem actualGramFiberPrimitive_basis (i:ℕ):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    actualGramFiberPrimitive G hH hP r C hC hB (actualGramFiberBasis G hH hP i)=
      actualGramFiberBasis G hH hP (r i):=by
  unfold actualGramFiberBasis
  rw [actualGramFiberPrimitive_word,Finsupp.mapDomain_single]

/-- The unique bounded extension has the same bound as the true
primitive, by original free roster density and the exact word read. -/
theorem actualGramFiberPrimitive_bound (v:actualGramFiber G hH hP):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    ‖actualGramFiberPrimitive G hH hP r C hC hB v‖≤C*‖v‖:=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  letI:=actualGramSeminorm G hH hP
  letI:=actualGramPreInner G hH hP
  have hd:=actualGramFiber_dense G hH hP
  refine hd.induction_on v ?_ ?_
  · exact isClosed_le ((actualGramFiberPrimitive G hH hP r C hC hB).continuous.norm)
      (continuous_const.mul continuous_norm)
  · intro a
    rw [actualGramFiberPrimitive_word]
    change ‖((SeparationQuotient.mk (Finsupp.mapDomain r a):SeparationQuotient (ℕ→₀ℂ)):Completion (SeparationQuotient (ℕ→₀ℂ)))‖≤C*‖((SeparationQuotient.mk a:SeparationQuotient (ℕ→₀ℂ)):Completion (SeparationQuotient (ℕ→₀ℂ)))‖
    simp only [Completion.norm_coe,SeparationQuotient.norm_mk]
    exact actualPrimitiveFree_bound G hH hP r C hC hB a

#print axioms XuGap.actualGramFiberPrimitive_word
#print axioms XuGap.actualGramFiberPrimitive_basis
#print axioms XuGap.actualGramFiberPrimitive_bound
end XuGap
