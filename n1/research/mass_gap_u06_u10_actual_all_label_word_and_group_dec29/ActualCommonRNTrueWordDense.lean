import XuGap.ActualCommonRNTrueWordTotality
import XuGap.ActualCommonRNSpectralStrong
noncomputable section
open Set MeasureTheory Filter Topology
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
  (w:ℕ→H)
include hDense hGround hTrans in
/-- A truly dense actual word-and-rational-combination roster remains
total on the very same common RN fibers. -/
theorem actualRNTrueWordDense_ae (e:ℕ→ℕ) (hE:DenseRange (w∘e)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      Dense (↑(Submodule.span ℂ (range (fun n=>actualGramFiberBasis G h.1 h.2 (e n)))):Set (actualGramFiber G h.1 h.2)):=by
  have he (n i:ℕ):∃ b:ℕ,dist (w (e b)) (w i)<1/(1+(n:ℝ)):=by
    obtain ⟨b,hb⟩:=Metric.denseRange_iff.1 hE (w i) (1/(1+(n:ℝ))) (by positivity)
    exact ⟨b,by simpa [Function.comp_def,dist_comm] using hb⟩
  choose b hb using he
  have hS(i:ℕ):Tendsto (fun n=>w (e (b n i))) atTop (𝓝 (w i)):=by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _=>dist_nonneg) (fun n=>(hb n i).le)
    simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨σ,hσ,hAE⟩:=actualRNStrongBasisSubsequence p P hDense hGround hTrans w (fun n i=>e (b n i)) id hS
  filter_upwards [hAE] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  apply actualGramFiberTrueWords_dense G h.1 h.2 e (fun n i=>e (b (σ n) i))
  · intro n i
    exact Submodule.subset_span (mem_range_self (b (σ n) i))
  · exact hl h
#print axioms XuGap.actualRNTrueWordDense_ae
end XuGap
