import XuGap.ActualCommonRNSpectralClosureData
import XuGap.ActualCommonRNSpectralMeasureMeasurable
import XuGap.ActualCommonRNSpectralClosureRead
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (w:ℕ→H) (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ)
  (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
/-- One chosen actual selected RN spectrum; the common Hilbert space and
operators are indexed by the same original central point. -/
structure ActualRNClosureChoice (l:Λ) where
  good:ActualRNGramGood p P w l
  data:
    let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
    letI:=actualGramFiberNorm G good.1 good.2
    letI:=actualGramFiberInner G good.1 good.2
    letI:=actualGramFiber_complete G good.1 good.2
    ActualRNClosureSpectrum S B (actualGramFiberBasis G good.1 good.2) r hMem

variable (choice:∀ l:Λ,Option (ActualRNClosureChoice p P w B r hMem l))
/-- Scalar selected spectral measure on original fundamental sections.
The null exceptional set may be assigned zero and does not require an
unphysical independent Hilbert space. -/
def actualRNChosenMeasure (i:ℕ) (l:Λ):Measure FourMomentum:=
  match choice l with
  | none=>0
  | some d=>
    let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
    letI:=actualGramFiberNorm G d.good.1 d.good.2
    letI:=actualGramFiberInner G d.good.1 d.good.2
    letI:=actualGramFiber_complete G d.good.1 d.good.2
    d.data.spectrum.μ (actualGramFiberBasis G d.good.1 d.good.2 i)

instance actualRNChosenMeasure_finite (i:ℕ) (l:Λ):IsFiniteMeasure (actualRNChosenMeasure p P w B r hMem choice i l):=by
  unfold actualRNChosenMeasure
  cases h:choice l with
  | none=>infer_instance
  | some d=>
    let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
    letI:=actualGramFiberNorm G d.good.1 d.good.2
    letI:=actualGramFiberInner G d.good.1 d.good.2
    letI:=actualGramFiber_complete G d.good.1 d.good.2
    exact d.data.spectrum.finite _

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hr:∀ n i,w (r n i)=B n (w i))
  (hSome:∀ᵐ l ∂actualCommonCenterMeasure p P,(choice l).isSome)

include hDense hGround hTrans hr hSome in
/-- Any actual conull selected closure family, including one with all
physical read constraints, has compact integrals equal to the true
original scalar RN read a.e. Selection of good representatives therefore
does not introduce a new spectral kernel. -/
theorem actualRNChosenMeasure_compact_ae (i:ℕ) (f:C_c(FourMomentum,ℝ)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      (∫ q,f q ∂actualRNChosenMeasure p P w B r hMem choice i l)=
      (actualCommonCentralRNGram p P (w i) (S.read (actualCompactRealSymbol f) (w i)) l).re:=by
  filter_upwards [hSome,actualRNClosureRead_ae p P hDense hGround hTrans w B r hr ⟨S.read (actualCompactRealSymbol f),hMem f⟩] with l hl hRead
  unfold actualRNChosenMeasure
  cases he:choice l with
  | none=>simp [he] at hl
  | some d=>
    let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
    letI:=actualGramFiberNorm G d.good.1 d.good.2
    letI:=actualGramFiberInner G d.good.1 d.good.2
    letI:=actualGramFiber_complete G d.good.1 d.good.2
    let K:=d.data
    let v:=actualGramFiberBasis G d.good.1 d.good.2 i
    change (∫ q,f q ∂actualSelectedCompactMeasure S B K.R hMem K.addClosed K.addLaw K.smulClosed K.smulLaw K.mulClosed K.mulLaw K.starClosed K.starLaw v)=_
    rw [actualSelectedCompactMeasure_read]
    change (⟪v,K.R ⟨S.read (actualCompactRealSymbol f),hMem f⟩ v⟫_ℂ).re=_
    exact congrArg Complex.re (hRead d.good K.R K.cont.continuous K.basis i i)

include hDense hGround hTrans hr hSome in
theorem actualRNChosenMeasure_borelMeasurable (i:ℕ) (A:Set FourMomentum) (hA:MeasurableSet A):
    AEMeasurable (fun l=>actualRNChosenMeasure p P w B r hMem choice i l A) (actualCommonCenterMeasure p P):=by
  apply actualSpectralMeasure_borelMeasurable
  · intro f
    exact (Complex.continuous_re.measurable.comp (actualCommonCentralRNGram_measurable p P (w i) (S.read (actualCompactRealSymbol f) (w i)))).aemeasurable.congr
      ((actualRNChosenMeasure_compact_ae p P w B r hMem choice hDense hGround hTrans hr hSome i f).mono (fun _ he=>he.symm))
  · exact hA
#print axioms XuGap.actualRNChosenMeasure_compact_ae
#print axioms XuGap.actualRNChosenMeasure_borelMeasurable
end XuGap
