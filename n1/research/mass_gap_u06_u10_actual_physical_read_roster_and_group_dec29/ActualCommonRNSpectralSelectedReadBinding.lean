import XuGap.ActualCommonRNSpectralSelectedJointAE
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
/-- Same actual original bounded Borel primitive and selected JointSpectrum
read coincide if it has deterministic bounded compact approximants on the
actual future cone. A common RN coefficient limit is derived from the
original strong read; selected strong convergence follows its constructed
spectrum. No extra selected read equality premise. -/
theorem actualRNSelectedReadBinding_ae (f:FourMomentum→ℂ) (hf:BoundedSymbol f)
    (hF:S.read f∈closure (range B))
    (c:ℕ→(C_c(FourMomentum,ℂ))) (C:ℝ) (hC:0≤C)
    (hBound:∀ n p,‖p.2‖≤p.1→‖c n p-f p‖≤C)
    (hLim:∀ p,‖p.2‖≤p.1→Tendsto (fun n=>c n p) atTop (𝓝 (f p))):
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
      J.read f=R ⟨S.read f,hF⟩:=by
  have hS (j:ℕ):Tendsto (fun n=>S.read (⇑(c n)) (w j)) atTop (𝓝 (S.read f (w j))):=
    actualFutureStrong S (fun n=>⇑(c n)) f (fun n=>actualCompactComplex_bounded (c n)) hf C hC hBound hLim (w j)
  have hAux(i j:ℕ):∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        Tendsto (fun n=>actualCommonCentralRNGram p P (w i) (S.read (⇑(c (σ n))) (w j)) l) atTop
          (𝓝 (actualCommonCentralRNGram p P (w i) (S.read f (w j)) l)):=
    actualRNCoefficientSubsequence p P hDense hGround hTrans (w i) (S.read f (w j)) (fun n=>S.read (⇑(c n)) (w j)) (hS j)
  choose σ hσ hAE using hAux
  have hall:=ae_all_iff.2 (fun i=>ae_all_iff.2 (hAE i))
  have hc:=ae_all_iff.2 (fun n=>actualRNClosureRead_ae p P hDense hGround hTrans w B r hr ⟨S.read (⇑(c n)),hMem _⟩)
  filter_upwards [hall,hc,actualRNClosureRead_ae p P hDense hGround hTrans w B r hr ⟨S.read f,hF⟩] with l hl hRead hfRead
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro R hR hBasis J hJ
  apply actualGramFiber_boundedUnique
  intro j
  apply actualGramFiber_ext_basis
  intro i
  let a:=actualGramFiberBasis G h.1 h.2 i
  let b:=actualGramFiberBasis G h.1 h.2 j
  have hT:Tendsto (fun n=>J.read (⇑(c n)) b) atTop (𝓝 (J.read f b)):=
    actualFutureStrong J (fun n=>⇑(c n)) f (fun n=>actualCompactComplex_bounded (c n)) hf C hC hBound hLim b
  have hCont:Continuous (fun x:actualGramFiber G h.1 h.2=>⟪a,x⟫_ℂ):=by fun_prop
  have ht:=hCont.continuousAt.tendsto.comp (hT.comp (hσ i j))
  have he(n:ℕ):⟪a,J.read (⇑(c (σ i j n))) b⟫_ℂ=
      actualCommonCentralRNGram p P (w i) (S.read (⇑(c (σ i j n))) (w j)) l:=by
    rw [hJ]
    exact hRead _ h R hR hBasis i j
  change Tendsto (fun n=>⟪a,J.read (⇑(c (σ i j n))) b⟫_ℂ) atTop (𝓝 ⟪a,J.read f b⟫_ℂ) at ht
  simp_rw [he] at ht
  exact (tendsto_nhds_unique ht (hl i j)).trans (hfRead h R hR hBasis i j).symm

#print axioms XuGap.actualRNSelectedReadBinding_ae
end XuGap
