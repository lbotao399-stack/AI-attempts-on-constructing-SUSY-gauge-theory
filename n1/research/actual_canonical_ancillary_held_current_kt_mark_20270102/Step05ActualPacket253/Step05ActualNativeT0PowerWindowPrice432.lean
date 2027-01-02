import Step05ActualNativeT0PowerWeighted432
import Step05ActualNativeGaugeCrossWindowProduct432

/-! Same original T0 power cross-window product price at two
actual physical periods, isolated from the Cauchy quantifiers.
Both weighted caps are supplied by true original T0 inverse mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators
variable {N M N' M':ℕ+}
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩
local instance :NeZero N'.val:=⟨N'.ne_zero⟩
local instance :NeZero M'.val:=⟨M'.ne_zero⟩
local instance :DecidableEq (RawTopOriginalGaugeSite432 N):=Classical.decEq _
local instance :DecidableEq (RawTopOriginalGaugeSite432 N'):= Classical.decEq _
local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance :PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "a"=>rawTopNativeFineGaugeAnchor432 N M step.L
local notation "a'"=>rawTopNativeFineGaugeAnchor432 N' M' step.L

def rawTopNativeT0PhysicalSplitRate432(step:ActualOrdinaryHistoryStep):ℝ:=
  let B:=144*(Real.exp 1)^2+((step.L:ℝ)⁻¹)^2
  let m:=((step.L:ℝ)⁻¹)^2
  splitRate 1 (1+B/20) ((20-m)/20)

def rawTopNativeT0PhysicalSplitCap432(step:ActualOrdinaryHistoryStep):ℝ:=
  let B:=144*(Real.exp 1)^2+((step.L:ℝ)⁻¹)^2
  let m:=((step.L:ℝ)⁻¹)^2
  let C:=m*((20:ℝ)⁻¹*splitConstant 1 (1+B/20) ((20-m)/20))
  C*3*(step.L:ℝ)^4*nativeShellConstant (rawTopNativeT0PhysicalSplitRate432 step/2)

theorem rawTopNativeT0PhysicalSplitWeighted432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(k:ℕ):
    0<rawTopNativeT0PhysicalSplitRate432 step∧
      rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 N M step.L) (rawTopNativeFineGaugeAnchor432 N M step.L)
        (rawTopNativeT0PhysicalSplitRate432 step/2) ((rawTopOriginalT0432 N step)^k) (rawTopNativeT0PhysicalSplitCap432 step^k):=
  by simpa only [rawTopNativeT0PhysicalSplitRate432,rawTopNativeT0PhysicalSplitCap432] using rawTopNativeActualT0PowerWeighted432 N M step hNM 1 zero_lt_one k

theorem rawTopNativeT0PowerWindowPrice432(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)(k:ℕ)
    (R δ:ℝ)(hδ:0≤δ)(x y:RawTopNativeGaugePhysicalWindow432 step.L P)
    (hx:dist (0:NativeSite M.val) (a (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x))≤R)
    (hy:dist (0:NativeSite M'.val) (a' (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y))≤R)
    (hX:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |((rawTopOriginalT0432 N step)^k) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x)
        (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w)-
       ((rawTopOriginalT0432 N' step)^k) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm x)
        (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w)|≤δ)
    (hY:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |(rawTopOriginalT0432 N step) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w)
        (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn y)-
       (rawTopOriginalT0432 N' step) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w)
        (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y)|≤δ):
    let γ:=rawTopNativeT0PhysicalSplitRate432 step
    let B:=rawTopNativeT0PhysicalSplitCap432 step
    |((rawTopOriginalT0432 N step)^(k+1)) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x)
      (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn y)-
     ((rawTopOriginalT0432 N' step)^(k+1)) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm x)
      (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y)|≤
       (B+B^k)*δ+2*B^k*B*Real.exp (-(γ/2)*((P:ℝ)-R)):=by
  intro γ B
  have hA:=rawTopNativeT0PhysicalSplitWeighted432 (N:=N) (M:=M) step hNM k
  have hB:=rawTopNativeT0PhysicalSplitWeighted432 (N:=N) (M:=M) step hNM 1
  have hC:=rawTopNativeT0PhysicalSplitWeighted432 (N:=N') (M:=M') step hNM' k
  have hD:=rawTopNativeT0PhysicalSplitWeighted432 (N:=N') (M:=M') step hNM' 1
  have hb:rawTopNativeRectCap432 a a (γ/2) (rawTopOriginalT0432 N step) B:=by simpa only [pow_one] using hB.2
  have hd:rawTopNativeRectCap432 a' a' (γ/2) (rawTopOriginalT0432 N' step) B:=by simpa only [pow_one] using hD.2
  have hγ:0≤γ/2:=by have h:=hA.1; positivity
  have hh:=rawTopNativeActualGaugeCrossWindowProduct432 (hNM:=hNM) (hNM':=hNM') P hn hm
    ((rawTopOriginalT0432 N step)^k) (rawTopOriginalT0432 N step)
    ((rawTopOriginalT0432 N' step)^k) (rawTopOriginalT0432 N' step) (γ/2) (B^k) B R δ δ
    hγ hδ hδ hA.2 hb hC.2 hd x y hx hy hX hY
  rw [←pow_succ,←pow_succ] at hh
  convert hh using 1 <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeT0PhysicalSplitWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeT0PowerWindowPrice432
