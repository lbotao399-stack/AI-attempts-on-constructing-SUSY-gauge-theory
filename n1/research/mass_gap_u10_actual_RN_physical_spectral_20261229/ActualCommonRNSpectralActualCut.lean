import XuGap.ActualCommonRNSpectralGaussianCut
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
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)
  (w:ℕ→H) (h0:w 0=F.vacuum)
  (a:ℕ→ℕ→ℕ) (ha:∀ n i,w (a n i)=S.read (actualEnergyGaussian n) (w i))
  (b:ℕ→ℕ) (hb:∀ i,w (b i)=S.cut 0 (w i))

include hDense hGround hTrans hP h0 ha hb in
/-- The literal original Gaussian spectral reads converge on the SAME
constructed RN roster to the actual rank-one E, with one global cofinal
sequence. The read family is measurable, and each primitive has norm
at most one. -/
theorem actualRNSpectralActualCut:
    ∃ σ:ℕ→ℕ,Tendsto σ atTop atTop ∧
      (∀ n i j,Measurable (fun l=>actualCommonCentralRNGram p P (w i) (w (a n j)) l))∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        ∀ h:ActualRNGramGood p P w l,
        let G:=fun j k=>actualCommonCentralRNGram p P (w j) (w k) l
        letI:=actualGramFiberNorm G h.1 h.2
        letI:=actualGramFiberInner G h.1 h.2
        ∃ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
          (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (a n i))∧
          (∀ n v,‖T n v‖≤‖v‖)∧
          (∀ i,Tendsto (fun n=>T (σ n) (actualGramFiberBasis G h.1 h.2 i)) atTop
            (𝓝 (⟪actualGramFiberBasis G h.1 h.2 0,actualGramFiberBasis G h.1 h.2 i⟫_ℂ•
              actualGramFiberBasis G h.1 h.2 0))):=by
  have hs:∀ i,Tendsto (fun n=>w (a n i)) atTop (𝓝 (w (b i))):=by
    intro i
    simpa only [ha,hb] using actualEnergyGaussian_strongCut S (w i)
  obtain ⟨σ,hσ,hstrong⟩:=actualRNStrongBasisSubsequence p P hDense hGround hTrans w a b hs
  have hc:∀ n A,MeasurableSet A→Commute (p A) (S.read (actualEnergyGaussian n)):=by
    intro n A hA
    exact actualSectorsReadComm S (p A)
      (actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p A) (P.graph A hA))
      (actualEnergyGaussian_bounded n)
  obtain ⟨hm,hFam⟩:=actualRNPrimitiveFamily_ae p P hDense hGround hTrans w
    (fun n=>S.read (actualEnergyGaussian n)) a ha hc
  refine ⟨σ,hσ,hm,?_⟩
  filter_upwards [hFam,hstrong,actualRNGroundCut_rankOne_ae p P hDense hGround hTrans hP w h0 b hb] with l hF hS hE
  intro h
  dsimp only
  let G:=fun j k=>actualCommonCentralRNGram p P (w j) (w k) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨T,hT,hNorm,_⟩:=hF h
  obtain ⟨E,hEr,hRank⟩:=hE h
  refine ⟨T,hT,?_,?_⟩
  · intro n v
    exact (hNorm n v).trans (by simpa using
      (mul_le_mul_of_nonneg_right (S.cost (actualEnergyGaussian_bounded n) 1 (actualEnergyGaussian_unit n)) (norm_nonneg v)))
  · intro i
    have hh:=hS h i
    simp only [←hT,←hEr,hRank] at hh
    exact hh

#print axioms XuGap.actualRNSpectralActualCut
end XuGap
