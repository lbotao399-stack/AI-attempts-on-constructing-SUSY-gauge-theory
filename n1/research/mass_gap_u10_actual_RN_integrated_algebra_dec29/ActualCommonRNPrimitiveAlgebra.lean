import XuGap.ActualCommonRNPrimitiveFamily
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H) (l:Λ) (h:ActualRNGramGood p P w l)

/-- Equal original H vectors give the identical canonical Gram basis
vector at every good point, not just an a.e. chosen equality. -/
theorem actualRNGramBasis_same (i j:ℕ) (hw:w i=w j):
    let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
    letI:=actualGramFiberNorm G h.1 h.2
    letI:=actualGramFiberInner G h.1 h.2
    actualGramFiberBasis G h.1 h.2 i=actualGramFiberBasis G h.1 h.2 j:=by
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [actualGramFiberBasis_read,G,hw,sub_self]

variable (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ) (hr:∀ n i,w (r n i)=B n (w i))

include hr in
theorem actualRNPrimitiveAlgebra:
    let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
    letI:=actualGramFiberNorm G h.1 h.2
    letI:=actualGramFiberInner G h.1 h.2
    ∀ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
      (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      (∀ n m k,B n*B m=B k→T n*T m=T k)∧(∀ n,B n=1→T n=1):=by
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro T hT
  constructor
  · intro n m k hEq
    apply actualGramFiber_boundedUnique
    intro i
    rw [ContinuousLinearMap.mul_apply,hT,hT,hT]
    apply actualRNGramBasis_same p P w l h
    rw [hr,hr,hr,←ContinuousLinearMap.mul_apply,hEq]
  · intro n hn
    apply actualGramFiber_boundedUnique
    intro i
    rw [ContinuousLinearMap.one_apply,hT]
    apply actualRNGramBasis_same p P w l h
    rw [hr,hn,ContinuousLinearMap.one_apply]

#print axioms XuGap.actualRNGramBasis_same
#print axioms XuGap.actualRNPrimitiveAlgebra
end XuGap
