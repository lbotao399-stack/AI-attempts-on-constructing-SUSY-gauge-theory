import Step05ActualNativeGaugeCrossWindowInversePrice432
import Step05ActualNativeG0GaugeWindowLocal432
import Step05ActualNativeG0InverseWeighted432

/-! Original G0 inverse comparison with all its physical input paid:
both matrices are actual G0, same genuine lifted stencil on the
common physical window, true positive shifted Gram and actual
weighted inverse tails before period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators
variable {N M N' M':ℕ+}
local instance g0CrossN:NeZero N.val:=⟨N.ne_zero⟩
local instance g0CrossM:NeZero M.val:=⟨M.ne_zero⟩
local instance g0CrossN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance g0CrossM':NeZero M'.val:=⟨M'.ne_zero⟩
local instance g0CrossMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance g0CrossMetric':PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "L"=>step.L
local notation "a"=>rawTopNativeFineGaugeAnchor432 N M L
local notation "a'"=>rawTopNativeFineGaugeAnchor432 N' M' L
theorem rawTopNativeG0PhysicalCrossWindow432(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)
    (hN:2*(L*P+L+1)<N.val)(hN':2*(L*P+L+1)<N'.val)
    (ρ:ℝ)(hρ:0<ρ)(R:ℝ)(x y:RawTopNativeGaugePhysicalWindow432 L P)
    (hx:dist (0:NativeSite M.val) (a (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x))≤R)
    (hy:dist (0:NativeSite M'.val) (a' (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y))≤R):
    let B:=144*(Real.exp ρ)^2+((L:ℝ)⁻¹)^2
    let m:=((L:ℝ)⁻¹)^2
    let W:=1+B/20
    let q:=(20-m)/20
    let γ:=splitRate ρ W q
    let K:=((20:ℝ)⁻¹*splitConstant ρ W q)*3*(L:ℝ)^4*nativeShellConstant (γ/2)
    0<γ ∧ 0≤K ∧
      |((rawTopOriginalG0432 N step)⁻¹) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn y)-
      ((rawTopOriginalG0432 N' step)⁻¹) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y)|≤
      2*K^2*B*Real.exp (-(γ/2)*((P:ℝ)-R)):=by
  classical
  intro B m W q γ K
  obtain ⟨hγ,hK,hUr,hUc⟩:=rawTopNativeG0InverseWeightedRowsCols432 N M step hNM ρ hρ
  obtain ⟨_,_,hVr,hVc⟩:=rawTopNativeG0InverseWeightedRowsCols432 N' M' step hNM' ρ hρ
  have hU:rawTopNativeRectCap432 a a (γ/2) ((rawTopOriginalG0432 N step)⁻¹) K:=⟨hK,hUr,hUc⟩
  have hV:rawTopNativeRectCap432 a' a' (γ/2) ((rawTopOriginalG0432 N' step)⁻¹) K:=⟨hK,hVr,hVc⟩
  have hB:0≤B:=by unfold B;positivity
  have hA:rawTopNativeRectCap432 a a ρ (rawTopOriginalG0432 N step) B:=
    ⟨hB,(rawTopNativeG0WeightedRowsCols432 N M step hNM ρ hρ.le).1,(rawTopNativeG0WeightedRowsCols432 N M step hNM ρ hρ.le).2⟩
  have hA':rawTopNativeRectCap432 a' a' ρ (rawTopOriginalG0432 N' step) B:=
    ⟨hB,(rawTopNativeG0WeightedRowsCols432 N' M' step hNM' ρ hρ.le).1,(rawTopNativeG0WeightedRowsCols432 N' M' step hNM' ρ hρ.le).2⟩
  have hUA:=Matrix.nonsing_inv_mul (rawTopOriginalG0432 N step) ((Matrix.isUnit_iff_isUnit_det _).mp (rawTopActualG0Positive432 (N:=N) step).isUnit)
  have hBV:=Matrix.mul_nonsing_inv (rawTopOriginalG0432 N' step) ((Matrix.isUnit_iff_isUnit_det _).mp (rawTopActualG0Positive432 (N:=N') step).isUnit)
  have hD:∀i j:RawTopNativeGaugePhysicalWindow432 L P,
    |rawTopOriginalG0432 N' step (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm i) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm j)-
     rawTopOriginalG0432 N step (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn i) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn j)|≤0:=by
    intro i j
    rw [rawTopNativeG0GaugeWindowLocal432 (hNM:=hNM) (hNM':=hNM') P hn hm hN hN' i j,sub_self,abs_zero]
  have hh:=rawTopNativeActualGaugeCrossWindowInversePrice432 (hNM:=hNM) (hNM':=hNM') P hn hm
    (rawTopOriginalG0432 N step) ((rawTopOriginalG0432 N step)⁻¹)
    (rawTopOriginalG0432 N' step) ((rawTopOriginalG0432 N' step)⁻¹)
    (by convert hUA using 1 <;> ext i j <;> simp [Matrix.one_apply])
    (by convert hBV using 1 <;> ext i j <;> simp [Matrix.one_apply])
    (γ/2) ρ K B R 0 (by linarith) hρ.le le_rfl hU hV hA hA' x y hx hy hD
  refine ⟨hγ,hK,hh.trans_eq ?_⟩
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0PhysicalCrossWindow432
