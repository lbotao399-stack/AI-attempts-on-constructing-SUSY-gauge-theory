import XuGap.ActualCommonRNSpectralCoefficientLimit
import XuGap.ActualCommonRNPrimitiveActualClosureCstar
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
/-- The literal norm-closure action has exact original RN coefficient
functions even for an operator not in the countable primitive roster.
Approximation and true original mixed read identify the same limit,
rather than introducing a separately measurable field of operators. -/
theorem actualRNClosureRead_ae (z:closure (range B)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ (R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2),
      Continuous R→
      (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      ∀ i j,⟪actualGramFiberBasis G h.1 h.2 i,R z (actualGramFiberBasis G h.1 h.2 j)⟫_ℂ=
        actualCommonCentralRNGram p P (w i) ((z:H→L[ℂ]H) (w j)) l:=by
  obtain ⟨s,hs,hlim⟩:=mem_closure_iff_seq_limit.1 z.property
  choose k hk using hs
  have hkLim:Tendsto (fun n=>B (k n)) atTop (𝓝 (z:H→L[ℂ]H)):=by simpa only [hk] using hlim
  let Z:=fun n=> (⟨B (k n),subset_closure (mem_range_self _)⟩:closure (range B))
  have hZ:Tendsto Z atTop (𝓝 z):=tendsto_subtype_rng.2 hkLim
  have hAux (i j:ℕ):∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        Tendsto (fun n=>actualCommonCentralRNGram p P (w i) (B (k (σ n)) (w j)) l) atTop
          (𝓝 (actualCommonCentralRNGram p P (w i) ((z:H→L[ℂ]H) (w j)) l)):=by
    have hx:Tendsto (fun n=>B (k n) (w j)) atTop (𝓝 ((z:H→L[ℂ]H) (w j))):=
      ((ContinuousLinearMap.apply ℂ H (w j)).continuous.continuousAt.tendsto.comp hkLim)
    exact actualRNCoefficientSubsequence p P hDense hGround hTrans (w i) ((z:H→L[ℂ]H) (w j)) (fun n=>B (k n) (w j)) hx
  choose σ hσ hAE using hAux
  have hall:=ae_all_iff.2 (fun i=>ae_all_iff.2 (hAE i))
  filter_upwards [hall] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro R hR hBasis i j
  let a:=actualGramFiberBasis G h.1 h.2 i
  let b:=actualGramFiberBasis G h.1 h.2 j
  have hc:Continuous (fun A:closure (range B)=>⟪a,R A b⟫_ℂ):=by fun_prop
  have ht:=hc.continuousAt.tendsto.comp (hZ.comp (hσ i j))
  have he (n:ℕ):⟪a,R (Z (σ i j n)) b⟫_ℂ=actualCommonCentralRNGram p P (w i) (B (k (σ i j n)) (w j)) l:=by
    dsimp [a,b,Z]
    rw [hBasis,actualGramFiberBasis_read]
    dsimp [G]
    rw [hr]
  change Tendsto (fun n=>⟪a,R (Z (σ i j n)) b⟫_ℂ) atTop (𝓝 ⟪a,R z b⟫_ℂ) at ht
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht (hl i j)
#print axioms XuGap.actualRNClosureRead_ae
end XuGap
