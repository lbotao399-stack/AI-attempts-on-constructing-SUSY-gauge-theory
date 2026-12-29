import XuGap.ActualCommonRNSpectralSelectedReadBinding
import XuGap.ActualCommonRNSpectralPhysicalApprox
import XuGap.ActualCommonRNSpectralFutureStrong
import XuGap.ActualCommonRNSpectralClosureRead
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported InnerProductSpace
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
  (hMem:∀ f:C_c(FourMomentum,ℂ),S.read (⇑f)∈closure (range B))


include hDense hGround hTrans hr in
/-- Countably many actual registered physical Borel symbols bind
simultaneously to the constructed selected spectrum on its common RN
carrier. Their compact eventual approximants are concrete below. -/
theorem actualRNSelectedPhysicalReadFamily_ae (f:ℕ→FourMomentum→ℂ) (hf:∀ n,BoundedSymbol (f n))
    (hF:∀ n,S.read (f n)∈closure (range B)) (hApprox:∀ n,ActualCompactApprox (f n)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ (R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2),
      Continuous R→
      (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      ∀ J:JointSpectrum (actualGramFiber G h.1 h.2),
      (∀ g:C_c(FourMomentum,ℂ),J.read (⇑g)=R ⟨S.read (⇑g),hMem g⟩)→
      ∀ n,J.read (f n)=R ⟨S.read (f n),hF n⟩:=by
  have hall (n:ℕ):
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ (R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2),
      Continuous R→
      (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      ∀ J:JointSpectrum (actualGramFiber G h.1 h.2),
      (∀ g:C_c(FourMomentum,ℂ),J.read (⇑g)=R ⟨S.read (⇑g),hMem g⟩)→
      J.read (f n)=R ⟨S.read (f n),hF n⟩:=by
    obtain ⟨c,C,hC,hB,hL⟩:=hApprox n
    obtain ⟨D,hD⟩:=(hf n).2
    apply actualRNSelectedReadBinding_ae p P hDense hGround hTrans w B r hr hMem (f n) (hf n) (hF n) c (C+D)
      (add_nonneg hC ((norm_nonneg (f n 0)).trans (hD 0)))
    · intro k q _
      exact (norm_sub_le _ _).trans (add_le_add (hB k q) (hD q))
    · intro q hq
      exact tendsto_const_nhds.congr' ((hL q hq).mono (fun k hk=>hk.symm))
  filter_upwards [ae_all_iff.2 hall] with l hl
  intro h
  dsimp only
  intro R hR hBasis J hJ n
  exact hl n h R hR hBasis J hJ
#print axioms XuGap.actualRNSelectedPhysicalReadFamily_ae
end XuGap
