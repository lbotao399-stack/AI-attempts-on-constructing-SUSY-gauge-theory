import XuGap.ActualCommonRNSpectralCompactUnitOriginal
import XuGap.ActualCommonRNSpectralCompactCost
import XuGap.ActualCommonRNSpectralUniformStrong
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
  (u:ℕ→ℕ) (hu:∀ n,B (u n)=S.read (actualCompactRealSymbol (actualCompactUnit n)))
  (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))

include hDense hGround hTrans hr hu in
/-- One common original cofinal approximate unit acts strongly as identity
on the actual completed RN fibers, with no independent nondegeneracy input. -/
theorem actualRNCompactUnit_ae:
    ∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ (R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2),
      (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      (∀ x y,dist (R x) (R y)≤dist x y)→
      ∀ (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B)),
      (∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)→
      ∀ v,Tendsto (fun n=>actualCompactSelectedRead S B R hMem (actualCompactUnit (σ n)) v) atTop (𝓝 v):=by
  have hs:∀ i,Tendsto (fun n=>w (r (u n) i)) atTop (𝓝 (w i)):=by
    intro i
    simpa only [hr,hu] using actualCompactUnit_original S (w i)
  obtain ⟨σ,hσ,hstrong⟩:=actualRNStrongBasisSubsequence p P hDense hGround hTrans w (fun n i=>r (u n) i) id hs
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hstrong] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro R hR hD hC hCR
  apply actualGramFiberStrongOfBasis G h.1 h.2 (fun n=>actualCompactSelectedRead S B R hMem (actualCompactUnit (σ n))) 1
  · intro n v
    have hc:=actualCompactSelectedRead_cost S B R hMem hC hCR hD (actualCompactUnit (σ n)) 1
      (fun p=>by rw [Real.norm_of_nonneg (actualCompactUnit_pos _ _)]; exact actualCompactUnit_le _ _)
    calc
      _≤‖actualCompactSelectedRead S B R hMem (actualCompactUnit (σ n))‖*‖v‖:=
        (actualCompactSelectedRead S B R hMem (actualCompactUnit (σ n))).le_opNorm v
      _≤1*‖v‖:=mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _=‖v‖:=one_mul _
  · intro v
    simp
  · intro i
    have he (n:ℕ):actualCompactSelectedRead S B R hMem (actualCompactUnit (σ n))
        (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r (u (σ n)) i):=by
      unfold actualCompactSelectedRead
      have e:(⟨S.read (actualCompactRealSymbol (actualCompactUnit (σ n))),hMem _⟩:closure (range B))=
        ⟨B (u (σ n)),subset_closure (mem_range_self _)⟩:=Subtype.ext (hu _).symm
      rw [e,hR]
    have hh:=hl h i
    change Tendsto (fun n=>actualGramFiberBasis G h.1 h.2 (r (u (σ n)) i)) atTop
      (𝓝 (actualGramFiberBasis G h.1 h.2 i)) at hh
    change Tendsto (fun n=>actualCompactSelectedRead S B R hMem (actualCompactUnit (σ n)) (actualGramFiberBasis G h.1 h.2 i)) atTop (𝓝 (actualGramFiberBasis G h.1 h.2 i))
    simp_rw [he]
    exact hh
#print axioms XuGap.actualRNCompactUnit_ae
end XuGap
