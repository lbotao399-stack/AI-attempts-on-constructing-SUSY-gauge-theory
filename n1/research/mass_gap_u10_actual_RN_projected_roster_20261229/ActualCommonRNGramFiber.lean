import XuGap.ActualCommonRNGramComplete
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)

def actualGramFiberInner:
    letI:=actualGramFiberNorm G hH hP
    InnerProductSpace ℂ (actualGramFiber G hH hP):=by
  letI:=actualGramSeminorm G hH hP
  letI:=actualGramPreInner G hH hP
  change InnerProductSpace ℂ (UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ)))
  infer_instance

theorem actualGramFiber_complete:
    letI:=actualGramFiberNorm G hH hP
    CompleteSpace (actualGramFiber G hH hP):=by
  letI:=actualGramSeminorm G hH hP
  change CompleteSpace (UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ)))
  infer_instance

theorem actualGramFiber_read (a b:ℕ→₀ℂ):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    ⟪actualGramFiberWord G hH hP a,actualGramFiberWord G hH hP b⟫_ℂ=actualFreeGramPair G a b:=by
  letI:=actualGramSeminorm G hH hP
  letI:=actualGramPreInner G hH hP
  change ⟪((SeparationQuotient.mk a:SeparationQuotient (ℕ→₀ℂ)):UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ))),
    ((SeparationQuotient.mk b:SeparationQuotient (ℕ→₀ℂ)):UniformSpace.Completion (SeparationQuotient (ℕ→₀ℂ)))⟫_ℂ=_
  rw [UniformSpace.Completion.inner_coe,SeparationQuotient.inner_mk_mk]
  rfl

variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H)

def ActualRNGramGood (l:Λ):Prop:=
  (∀ i j,conj (actualCommonCentralRNGram p P (w i) (w j) l)=
    actualCommonCentralRNGram p P (w j) (w i) l) ∧
  (∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*actualCommonCentralRNGram p P (w i) (w j) l).re)

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualRNGramGood_ae:∀ᵐ l ∂actualCommonCenterMeasure p P,ActualRNGramGood p P w l:=by
  filter_upwards [actualCommonRNGram_hermitian p P hDense hGround hTrans w,
    actualCommonRNGramPSD_ae p P hDense hGround hTrans w] with l h1 h2
  refine ⟨h1,fun n a=>?_⟩
  exact (h2 n a).1

/-- A canonical completed Hilbert fiber on the conull actual RN Gram
good points. This is a dependent completion of the actual roster,
not an externally postulated family H_l. -/
def actualRNGramFiber (l:{l:Λ // ActualRNGramGood p P w l}):Type:=
  actualGramFiber (fun i j=>actualCommonCentralRNGram p P (w i) (w j) l) l.property.1 l.property.2

#print axioms XuGap.actualGramFiberInner
#print axioms XuGap.actualGramFiber_complete
#print axioms XuGap.actualGramFiber_read
#print axioms XuGap.actualRNGramGood_ae
#print axioms XuGap.actualRNGramFiber
end XuGap
