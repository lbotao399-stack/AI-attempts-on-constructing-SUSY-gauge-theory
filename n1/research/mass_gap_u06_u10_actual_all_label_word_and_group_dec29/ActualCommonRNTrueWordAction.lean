import XuGap.ActualCommonRNSpectralStrong
import XuGap.ActualCommonRNSpectralClosureRead
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (w:ℕ→H) (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ) (hr:∀ n i,w (r n i)=B n (w i))

include hDense hGround hTrans hr in
/-- Countably many true original field-word extensions are preserved by the
same RN norm-closure action. The actual partial column operators need not
be primitive roster elements. Their strong limit on the original prefix
is the actual next word; any selected field realization with the same
partial column limits therefore has the literal next word. -/
theorem actualRNTrueWordAction_ae (C:ℕ→ℕ→closure (range B)) (i k:ℕ→ℕ)
    (hOriginal:∀ j,Tendsto (fun n=>(C j n:H→L[ℂ]H) (w (i j))) atTop (𝓝 (w (k j)))):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ (R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2),
      Continuous R→
      (∀ n a,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 a)=actualGramFiberBasis G h.1 h.2 (r n a))→
      ∀ j v,Tendsto (fun n=>R (C j n) (actualGramFiberBasis G h.1 h.2 (i j))) atTop (𝓝 v)→
        v=actualGramFiberBasis G h.1 h.2 (k j):=by
  have hAux(j a:ℕ):∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        Tendsto (fun n=>actualCommonCentralRNGram p P (w a) ((C j (σ n):H→L[ℂ]H) (w (i j))) l) atTop
          (𝓝 (actualCommonCentralRNGram p P (w a) (w (k j)) l)):=
    actualRNCoefficientSubsequence p P hDense hGround hTrans (w a) (w (k j))
      (fun n=>(C j n:H→L[ℂ]H) (w (i j))) (hOriginal j)
  choose σ hσ hAE using hAux
  have hall:=ae_all_iff.2 (fun j=>ae_all_iff.2 (hAE j))
  have hc:=ae_all_iff.2 (fun j=>ae_all_iff.2 (fun n=>actualRNClosureRead_ae p P hDense hGround hTrans w B r hr (C j n)))
  filter_upwards [hall,hc] with l hl hRead
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro R hR hBasis j v hv
  apply actualGramFiber_ext_basis
  intro a
  let z:=actualGramFiberBasis G h.1 h.2 a
  have hCont:Continuous (fun x:actualGramFiber G h.1 h.2=>⟪z,x⟫_ℂ):=by fun_prop
  have ht:=hCont.continuousAt.tendsto.comp (hv.comp (hσ j a))
  have he (n:ℕ):⟪z,R (C j (σ j a n)) (actualGramFiberBasis G h.1 h.2 (i j))⟫_ℂ=
      actualCommonCentralRNGram p P (w a) ((C j (σ j a n):H→L[ℂ]H) (w (i j))) l:=
    hRead j _ h R hR hBasis a (i j)
  change Tendsto (fun n=>⟪z,R (C j (σ j a n)) (actualGramFiberBasis G h.1 h.2 (i j))⟫_ℂ) atTop (𝓝 ⟪z,v⟫_ℂ) at ht
  simp_rw [he] at ht
  rw [actualGramFiberBasis_read]
  exact tendsto_nhds_unique ht (hl j a)
#print axioms XuGap.actualRNTrueWordAction_ae
end XuGap
