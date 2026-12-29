import XuGap.ActualCommonRNSpectralDifference
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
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

include hDense hGround hTrans in
/-- Literal original H strong convergence on the whole countable roster
yields a single common subsequence on the same normalized RN fibers.
This is not inferred from independent fiber spectral laws. -/
theorem actualRNStrongBasisSubsequence (w:ℕ→H)
    (a:ℕ→ℕ→ℕ) (b:ℕ→ℕ)
    (hs:∀ i,Tendsto (fun n=>w (a n i)) atTop (𝓝 (w (b i)))):
    ∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        ∀ h:ActualRNGramGood p P w l,
        ∀ i:ℕ,
        let G:=fun j k=>actualCommonCentralRNGram p P (w j) (w k) l
        letI:=actualGramFiberNorm G h.1 h.2
        letI:=actualGramFiberInner G h.1 h.2
        Tendsto (fun n=>actualGramFiberBasis G h.1 h.2 (a (σ n) i)) atTop
          (𝓝 (actualGramFiberBasis G h.1 h.2 (b i))):=by
  have he:∀ i,Tendsto (fun n=>w (a n i)-w (b i)) atTop (𝓝 0):=by
    intro i
    simpa using ((hs i).sub_const (w (b i)))
  obtain ⟨σ,hσ,hSum⟩:=actualRNCommonSquareSubsequence (fun n i=>w (a n i)-w (b i)) he
  refine ⟨σ,hσ,?_⟩
  have ht:=ae_all_iff.2 (fun i=>actualRNSummableDensity_ae p P hDense hGround hTrans
    (fun n=>w (a (σ n) i)-w (b i)) (hSum i))
  filter_upwards [ht,actualRNGramBasisDifference_ae p P hDense hGround hTrans w] with l hl hd
  intro h i
  dsimp only
  let G:=fun j k=>actualCommonCentralRNGram p P (w j) (w k) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh:=hl i
  have heq:∀ n,Real.sqrt (actualCommonCentralRN p P (w (a (σ n) i)-w (b i)) l)=
      ‖actualGramFiberBasis G h.1 h.2 (a (σ n) i)-actualGramFiberBasis G h.1 h.2 (b i)‖:=by
    intro n
    rw [←hd h (a (σ n) i) (b i),Real.sqrt_sq (norm_nonneg _)]
  have hsqrt:=Real.continuous_sqrt.continuousAt.tendsto.comp hh
  simpa only [Function.comp_def,heq,Real.sqrt_zero] using hsqrt

#print axioms XuGap.actualRNStrongBasisSubsequence
end XuGap
