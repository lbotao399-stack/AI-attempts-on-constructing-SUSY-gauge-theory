import XuGap.ActualCommonRNPrimitiveActualClosure
import XuGap.ActualCommonRNSpectralUniformStrong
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
  (w:ℕ→H) (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ) (hr:∀ n i,w (r n i)=B n (w i))
  (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))

include hDense hGround hTrans hr hB in
/-- The actual norm-closure representation on the same RN carrier
is nondegenerate when its ORIGINAL approximate unit converges strongly:
one global cofinal subsequence converges strongly to identity on
every vector on one common conull set. -/
theorem actualRNApproximateIdentity_ae
    (hSub:∀ n m:ℕ,∃ k:ℕ,B k=B n-B m)
    (idx:ℕ→ℕ) (hBound:∀ n,‖B (idx n)‖≤1)
    (hStrong:∀ v:H,Tendsto (fun n=>B (idx n) v) atTop (𝓝 v)):
    ∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        ∀ h:ActualRNGramGood p P w l,
        let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
        letI:=actualGramFiberNorm G h.1 h.2
        letI:=actualGramFiberInner G h.1 h.2
        ∃ R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
          UniformContinuous R∧
          (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=
            actualGramFiberBasis G h.1 h.2 (r n i))∧
          (∀ x y,dist (R x) (R y)≤dist x y)∧
          (∀ v,Tendsto (fun n=>R ⟨B (idx (σ n)),subset_closure (mem_range_self (idx (σ n)))⟩ v) atTop (𝓝 v)):=by
  have hs:∀ i,Tendsto (fun n=>w (r (idx n) i)) atTop (𝓝 (w i)):=by
    intro i
    simpa only [hr] using hStrong (w i)
  obtain ⟨σ,hσ,hS⟩:=actualRNStrongBasisSubsequence p P hDense hGround hTrans w
    (fun n=>r (idx n)) id hs
  obtain ⟨_,hF⟩:=actualRNPrimitiveFamily_ae p P hDense hGround hTrans w B r hr hB
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hS,hF,actualRNPrimitiveActualClosure_ae p P hDense hGround hTrans w B r hr hB hSub] with l hS hF hC
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨R,hR,hRead,hDist⟩:=hC h
  obtain ⟨T,hT,hNorm,_⟩:=hF h
  have hSame:∀ n,R ⟨B n,subset_closure (mem_range_self n)⟩=T n:=by
    intro n
    apply actualGramFiber_boundedUnique
    intro i
    rw [hRead,hT]
  refine ⟨R,hR,hRead,hDist,?_⟩
  have hn:∀ n v,‖T (idx (σ n)) v‖≤‖v‖:=fun n v=>
    (hNorm _ v).trans (mul_le_of_le_one_left (norm_nonneg _) (hBound _))
  have hb:∀ i,Tendsto (fun n=>T (idx (σ n)) (actualGramFiberBasis G h.1 h.2 i)) atTop
      (𝓝 ((1:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2) (actualGramFiberBasis G h.1 h.2 i))):=by
    intro i
    rw [ContinuousLinearMap.one_apply]
    have he:(fun n=>T (idx (σ n)) (actualGramFiberBasis G h.1 h.2 i))=
      fun n=>actualGramFiberBasis G h.1 h.2 (r (idx (σ n)) i):=funext (fun n=>hT (idx (σ n)) i)
    rw [he]
    exact hS h i
  have hh:=actualGramFiberStrongOfBasis G h.1 h.2 (fun n=>T (idx (σ n))) 1 hn (by simp) hb
  intro v
  simpa only [hSame,ContinuousLinearMap.one_apply] using hh v

#print axioms XuGap.actualRNApproximateIdentity_ae
end XuGap
