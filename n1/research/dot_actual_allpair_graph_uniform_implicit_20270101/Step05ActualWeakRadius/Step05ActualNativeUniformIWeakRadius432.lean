import Step05ActualNativeUniformIImplicitGraph432
import Step05ActualNativeUniformIBorelLocalBranch432

/-! One weak radius before frame roster I/L for actual selected
Borel frame jets. The genuine logarithm cap is linear in ε; choose
strictly inside both the actual uniformly bounded Hessian chart
and the genuine completed-Y high-order radius. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator ContDiff
open Filter Topology

theorem rawTopNativeActualUniformIWeakRadius432(K:ℕ)(δF:ℝ)(hδ:0<δF):
    ∃ε r B:ℝ,0<ε∧ε<δF∧ε≤actualOldNativeUniformDeltaF432∧
      ε<r∧3*actualOldNativeUniformLogBound432 ε<r∧1≤B∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
        ∀(A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
        ‖A-actualOldBasedFlatBank432‖<r→‖z‖<r→‖actualOldBasedJacobian432 A z-frameH0‖≤(1/2:ℝ))∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
        ∀(A:ActualOldBasedMatrixBank432 I)(ψ:ActualOldBasedMatrixBank432 I→FrameVec I),
        ‖A-actualOldBasedFlatBank432‖<r→‖ψ A‖<r→ContDiffAt ℝ K ψ A→
        (∀ᶠ A' in 𝓝 A,actualOldBasedFrameY432 A' (ψ A')=0)→∀k:ℕ,1≤k→k≤K→
        ‖iteratedFDeriv ℝ k (fun a:ActualOldBasedMatrixBank432 I=>(a,ψ a)) A‖≤B):=by
  obtain ⟨rY,B,hrY,hB,hY⟩:=rawTopNativeActualUniformIImplicitGraph432 K
  obtain ⟨rH,hrH,hH⟩:=actualOldNativeBasedUniformThreshold432
  let r:=min rY rH
  have hr:0<r:=lt_min hrY hrH
  let C:ℝ:=3*(Real.pi/2)*(Real.pi/2+2)*12
  have hC:0≤C:=by unfold C;positivity
  let ε:=min (δF/2) (min (actualOldNativeUniformDeltaF432/2) (r/(2*(1+C))))
  have hpos:0<2*(1+C):=by linarith
  have hε:0<ε:=lt_min (by positivity) (lt_min (by linarith [actualOldNativeUniformThresholdSpec432.2.1]) (div_pos hr hpos))
  have hεδ:ε≤δF/2:=min_le_left _ _
  have hεu:ε≤actualOldNativeUniformDeltaF432/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hεr:ε≤r/(2*(1+C)):=(min_le_right _ _).trans (min_le_right _ _)
  have her:ε<r:=hεr.trans_lt ((div_lt_iff₀ hpos).2 (by nlinarith))
  have hCr:C*ε<r:=by
    apply (mul_le_mul_of_nonneg_left hεr hC).trans_lt
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ hpos).2 (by nlinarith)
  refine ⟨ε,r,B,hε,by linarith,by linarith [actualOldNativeUniformThresholdSpec432.2.1],
    her,?_,hB,?_,?_⟩
  · have he:3*actualOldNativeUniformLogBound432 ε=C*ε:=by unfold actualOldNativeUniformLogBound432 C;ring
    rw [he];exact hCr
  · intro I _ _ _ A z hA hz
    exact hH I A z (hA.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _))
  · intro I _ _ _ A ψ hA hz hs he k hk1 hk
    exact hY I A ψ (hA.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _)) hs he k hk1 hk

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualUniformIWeakRadius432
