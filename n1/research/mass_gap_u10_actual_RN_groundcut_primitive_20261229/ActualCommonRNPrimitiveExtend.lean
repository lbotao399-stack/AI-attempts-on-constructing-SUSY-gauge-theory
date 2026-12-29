import XuGap.ActualCommonRNPrimitiveFree
import Mathlib.Analysis.Normed.Module.Completion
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

include hC hB in
theorem actualPrimitiveFree_bound:
    letI:=actualGramSeminorm G hH hP
    letI:=actualGramPreInner G hH hP
    ∀ a:ℕ→₀ℂ,‖Finsupp.mapDomain r a‖≤C*‖a‖:=by
  letI:=actualGramSeminorm G hH hP
  letI:=actualGramPreInner G hH hP
  intro a
  have h:=hB a
  have ha (a:ℕ→₀ℂ):‖a‖^2=(actualFreeGramPair G a a).re:=by
    change ‖a‖^2=(⟪a,a⟫_ℂ).re
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
  rw [←ha,←ha] at h
  have hh:(C*‖a‖)^2=C^2*‖a‖^2:=mul_pow _ _ _
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC (norm_nonneg _)) (by nlinarith [h,hh])

/-- The roster's literal bounded operator index map descends to the
actual Gram radical quotient and extends to the canonical completed
fiber. The norm bound came from the actual RN inequality, not assumed
abstract field decomposability. -/
def actualGramFiberPrimitive:
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    actualGramFiber G hH hP→L[ℂ]actualGramFiber G hH hP:=by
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
  change Completion Q→L[ℂ]Completion Q
  exact Fq.extend Completion.toComplL Completion.denseRange_coe (Completion.isUniformInducing_coe Q)

#print axioms XuGap.actualPrimitiveFree_bound
#print axioms XuGap.actualGramFiberPrimitive
end XuGap
