import XuGap.ActualCommonRNTrueWordAction
import XuGap.ActualCommonRNFieldRegister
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
variable (A:ℕ→ActualRNFullFieldRegister S.resolution) (i k:ℕ→ℕ)
  (hv:∀ j,S.resolution.Rapid (w (i j)))
  (hAct:∀ j,(((A j).act ⟨w (i j),hv j⟩):H)=w (k j))
  (hMem:∀ j n:ℕ,(∑ a∈Finset.range n,(A j).cols a*S.resolution.band a)∈closure (range B))
include hDense hGround hTrans hr hAct in
/-- Exact original and selected smooth field actions, built by full-output
columns and actual unit-band input, are the same RN word action.
Only the literal bounded partial-column read equality is needed. -/
theorem actualRNTrueWordFieldAction_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ (R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2),
      Continuous R→
      (∀ n a,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 a)=actualGramFiberBasis G h.1 h.2 (r n a))→
      ∀ J:JointSpectrum (actualGramFiber G h.1 h.2),
      ∀ D:ℕ→ActualRNFullFieldRegister J.resolution,
      (∀ j n,R ⟨∑ a∈Finset.range n,(A j).cols a*S.resolution.band a,hMem j n⟩=
        ∑ a∈Finset.range n,(D j).cols a*J.resolution.band a)→
      ∀ (hV:∀ j,J.resolution.Rapid (actualGramFiberBasis G h.1 h.2 (i j))) j,
        (((D j).act ⟨actualGramFiberBasis G h.1 h.2 (i j),hV j⟩):actualGramFiber G h.1 h.2)=
          actualGramFiberBasis G h.1 h.2 (k j):=by
  let C:=fun j n=>(⟨∑ a∈Finset.range n,(A j).cols a*S.resolution.band a,hMem j n⟩:closure (range B))
  have hOriginal(j:ℕ):Tendsto (fun n=>(C j n:H→L[ℂ]H) (w (i j))) atTop (𝓝 (w (k j))):=by
    rw [←hAct j]
    change Tendsto _ atTop (𝓝 (actualRNFieldTotal S.resolution (A j).cols ⟨w (i j),hv j⟩))
    simpa only [C,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply] using
      (actualRNFieldColumn_summable S.resolution (A j).cols (A j).m (A j).K (A j).Knonneg (A j).Kbound ⟨w (i j),hv j⟩).hasSum.tendsto_sum_nat
  filter_upwards [actualRNTrueWordAction_ae p P hDense hGround hTrans w B r hr C i k hOriginal] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro R hR hB J D hRead hV j
  apply hl h R hR hB j
  change Tendsto (fun n=>R (C j n) _) atTop (𝓝 (actualRNFieldTotal J.resolution (D j).cols ⟨_,hV j⟩))
  have hEq(n:ℕ):R (C j n)=∑ a∈Finset.range n,(D j).cols a*J.resolution.band a:=hRead j n
  simp_rw [hEq,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]
  exact (actualRNFieldColumn_summable J.resolution (D j).cols (D j).m (D j).K (D j).Knonneg (D j).Kbound ⟨_,hV j⟩).hasSum.tendsto_sum_nat
#print axioms XuGap.actualRNTrueWordFieldAction_ae
end XuGap
