import Step05ActualNativeT0Weighted432

/-! All powers of the same original T0 carry the genuine before-period
weighted row/column estimate, with no independent fitted propagator. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩
local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>RawTopOriginalGaugeSite432 N
local instance :DecidableEq Y:=Classical.decEq _

theorem rawTopNativeActualT0PowerWeighted432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (ρ:ℝ)(hρ:0<ρ)(k:ℕ):
    let a:=rawTopNativeFineGaugeAnchor432 N M step.L
    let B:=144*(Real.exp ρ)^2+((step.L:ℝ)⁻¹)^2
    let m:=((step.L:ℝ)⁻¹)^2
    let W:=1+B/20
    let q:=(20-m)/20
    let γ:=splitRate ρ W q
    let C:=m*((20:ℝ)⁻¹*splitConstant ρ W q)
    let K0:=C*3*(step.L:ℝ)^4*nativeShellConstant (γ/2)
    0<γ∧rawTopNativeRectCap432 a a (γ/2) ((rawTopOriginalT0432 N step)^k) (K0^k):=by
  intro a B m W q γ C K0
  obtain ⟨hγ,hK,hR,hC⟩:=rawTopNativeT0WeightedRowsCols432 N M step hNM ρ hρ
  have hT:rawTopNativeRectCap432 a a (γ/2) (rawTopOriginalT0432 N step) K0:=⟨hK,hR,hC⟩
  refine ⟨hγ,?_⟩
  induction k with
  | zero=>simpa using rawTopNativeRectCapOne432 a (γ/2)
  | succ k ih=>
    rw [pow_succ,pow_succ]
    exact rawTopNativeRectCapProduct432 a a a (γ/2) (by positivity)
      ((rawTopOriginalT0432 N step)^k) (rawTopOriginalT0432 N step) (K0^k) K0 ih hT
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualT0PowerWeighted432
