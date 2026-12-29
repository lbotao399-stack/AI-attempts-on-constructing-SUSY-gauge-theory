import XuGap.ActualCommonRNTrueGeneratedDense
import XuGap.ActualCommonRNTrueWordList
noncomputable section
open Set MeasureTheory Filter Topology
namespace XuGap
set_option maxHeartbeats 1000000
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (w:ℕ→H)
include hDense hGround hTrans in
/-- Original true word/rational expression enumeration gives actual
generated Hilbert density on each selected common fiber. Selected
prefix actions are exactly the previously proved same-K actual reads. -/
theorem actualRNTrueGeneratedFromActualWordReads_ae (e:ActualRNWordExpression→ℕ) (enum:ℕ→ActualRNWordExpression)
    (a:List ℕ→ℕ) (ell:ℕ→List ℕ) (hIndex:∀ n,w (e (.word n))=w (a (ell n)))
    (hAdd:∀ a b,w (e (.add a b))=w (e a)+w (e b))
    (hScale:∀ c a,w (e (.scale c a))=actualRatComplex c•w (e a))
    (hE:DenseRange (w∘e∘enum)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ T:JointSpectrum (actualGramFiber G h.1 h.2),
      ∀ F0:ContinuumFields T.resolution ι,
      ∀ A0:ℕ→F0.fields univ,
      ∀ hv:∀ l,T.resolution.Rapid (actualGramFiberBasis G h.1 h.2 (a l)),
      ((F0.vacuum:actualGramFiber G h.1 h.2)=actualGramFiberBasis G h.1 h.2 (a []))→
      (∀ n l,((A0 n).val.act ⟨actualGramFiberBasis G h.1 h.2 (a l),hv l⟩:actualGramFiber G h.1 h.2)=
        actualGramFiberBasis G h.1 h.2 (a (n::l)))→
      Dense (↑(F0.generated.map T.resolution.smooth.subtype):Set (actualGramFiber G h.1 h.2)):=by
  filter_upwards [actualRNTrueGeneratedDense_ae p P hDense hGround hTrans w e enum hAdd hScale hE,actualRNGramFiberLinear_ae p P hDense hGround hTrans w] with l hl hLin
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro T F0 A0 hv h0 hs
  apply hl h (F0.generated.map T.resolution.smooth.subtype)
  intro n
  have he:actualGramFiberBasis G h.1 h.2 (e (.word n))=actualGramFiberBasis G h.1 h.2 (a (ell n)):=by
    have hOne:actualRatComplex ((1,0):ℚ×ℚ)=1:=by
      apply Complex.ext
      · change (((1:ℚ):ℝ)) = (1:ℂ).re; norm_num
      · change (((0:ℚ):ℝ)) = (1:ℂ).im; norm_num
    have h1:actualRatComplex (1,0)•w (e (.word n))=w (a (ell n)):=by rw [hOne,one_smul,hIndex]
    simpa only [hOne,one_smul] using (hLin h).2 _ _ (1,0) h1
  rw [he]
  exact actualRNTrueWordList_generated F0 A0 (fun l=>actualGramFiberBasis G h.1 h.2 (a l)) hv h0.symm hs (ell n)
#print axioms XuGap.actualRNTrueGeneratedFromActualWordReads_ae
end XuGap
