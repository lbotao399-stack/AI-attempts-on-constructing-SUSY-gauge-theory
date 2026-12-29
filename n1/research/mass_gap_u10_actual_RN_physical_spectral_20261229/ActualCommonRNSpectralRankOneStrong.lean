import XuGap.ActualCommonRNSpectralUniformStrong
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
/-- Actual Gaussian spectral family converges strongly on EVERY vector
of the same normalized canonical RN fiber, to the literal rank-one
ground projection. No separate chosen fiber limits. -/
theorem actualRNSpectralRankOneStrong:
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
          (∀ v,Tendsto (fun n=>T (σ n) v) atTop
            (𝓝 (⟪actualGramFiberBasis G h.1 h.2 0,v⟫_ℂ•
              actualGramFiberBasis G h.1 h.2 0))):=by
  obtain ⟨σ,hσ,hm,he⟩:=actualRNSpectralActualCut p P hDense hGround hTrans hP w h0 a ha b hb
  refine ⟨σ,hσ,hm,?_⟩
  filter_upwards [he,actualCommonRNGram_vacuum_normalized p P hDense hGround hTrans] with l he hV
  intro h
  dsimp only
  let G:=fun j k=>actualCommonCentralRNGram p P (w j) (w k) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨T,hT,hN,hB⟩:=he h
  refine ⟨T,hT,hN,?_⟩
  let Ω:=actualGramFiberBasis G h.1 h.2 0
  let E:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2:=(innerSL ℂ Ω).smulRight Ω
  have hn:‖Ω‖=1:=by
    have hf:⟪Ω,Ω⟫_ℂ=1:=by
      rw [actualGramFiberBasis_read]
      dsimp [G]
      rwa [h0]
    have heq:=inner_self_eq_norm_sq_to_K (𝕜:=ℂ) Ω
    rw [hf] at heq
    have hh:=congrArg Complex.re heq
    norm_num at hh
    rw [←Complex.ofReal_pow,Complex.ofReal_re] at hh
    have hh1:=congrArg Real.sqrt hh
    simpa [Real.sqrt_sq (norm_nonneg Ω)] using hh1.symm
  have hE:∀ v,‖E v‖≤‖v‖:=by
    intro v
    change ‖⟪Ω,v⟫_ℂ • Ω‖≤‖v‖
    rw [norm_smul,hn,mul_one]
    simpa only [hn,one_mul] using norm_inner_le_norm Ω v
  exact actualGramFiberStrongOfBasis G h.1 h.2 (fun n=>T (σ n)) E
    (fun n=>hN (σ n)) hE hB

#print axioms XuGap.actualRNSpectralRankOneStrong
end XuGap
