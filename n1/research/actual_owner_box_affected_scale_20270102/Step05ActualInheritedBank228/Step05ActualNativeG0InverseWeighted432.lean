import Step05ActualNativeG0Resolvent432
import Step05ActualNativeGaugeCellShell432

/-! Actual original G0 inverse. Before-period exponential
weighted row and column caps now use the literal gauge-slot
fibre, no shell or external inverse callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance g0InvWeightN:NeZero N.val:=⟨N.ne_zero⟩
local instance g0InvWeightM:NeZero M.val:=⟨M.ne_zero⟩
local instance g0InvWeightMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "K" => RawTopOriginalGaugeSite432 N

theorem rawTopNativeG0InverseWeightedRowsCols432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(ρ:ℝ)(hρ:0<ρ):
    let a:=rawTopNativeFineGaugeAnchor432 N M step.L
    let B:=144*(Real.exp ρ)^2+((step.L:ℝ)⁻¹)^2
    let m:=((step.L:ℝ)⁻¹)^2
    let W:=1+B/20
    let q:=(20-m)/20
    let γ:=splitRate ρ W q
    let C:=((20:ℝ)⁻¹*splitConstant ρ W q)
    let K0:=C*3*(step.L:ℝ)^4*nativeShellConstant (γ/2)
    0<γ∧0≤K0∧
    (∀i:K,∑j:K,rawTopNativeRectWeight432 a a (γ/2) ((rawTopOriginalG0432 N step)⁻¹) i j≤K0)∧
    (∀j:K,∑i:K,rawTopNativeRectWeight432 a a (γ/2) ((rawTopOriginalG0432 N step)⁻¹) i j≤K0):=by
  intro a B m W q γ C K0
  obtain ⟨hγ,hInv⟩:=rawTopNativeG0UniformBeforePeriodInverse432 N M step hNM ρ hρ
  change ∀i j:K,|((rawTopOriginalG0432 N step)⁻¹) i j|≤(20:ℝ)⁻¹*splitConstant ρ W q*Real.exp (-γ*dist (a i) (a j)) at hInv
  have hC:0≤C:=by
    have hh:=hInv (Classical.choice (inferInstance:Nonempty K)) (Classical.choice (inferInstance:Nonempty K))
    simpa only [dist_self,mul_zero,Real.exp_zero,mul_one] using (abs_nonneg _).trans hh
  have hShell:0≤nativeShellConstant (γ/2):=tsum_nonneg (fun _=>by positivity)
  have hK:0≤K0:=by unfold K0;positivity
  have hPt(i j:K):rawTopNativeRectWeight432 a a (γ/2) ((rawTopOriginalG0432 N step)⁻¹) i j≤
      C*Real.exp (-(γ/2)*dist (a i) (a j)):=by
    unfold rawTopNativeRectWeight432
    refine (mul_le_mul_of_nonneg_left (hInv i j) (Real.exp_pos _).le).trans_eq ?_
    dsimp [C]
    rw [show Real.exp (γ/2*dist (a i) (a j))*(((20:ℝ)⁻¹*splitConstant ρ W q)*Real.exp (-γ*dist (a i) (a j)))=
        ((20:ℝ)⁻¹*splitConstant ρ W q)*(Real.exp (γ/2*dist (a i) (a j))*Real.exp (-γ*dist (a i) (a j))) by ring]
    rw [←Real.exp_add]
    congr 1
    ring
  refine ⟨hγ,hK,?_,?_⟩
  · intro i
    refine (Finset.sum_le_sum (fun j _=>hPt i j)).trans ?_
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (rawTopNativeGaugeCellShell432 N M step.L step.hL hNM (γ/2) (by linarith) (a i)) hC).trans_eq (by unfold K0;ring)
  · intro j
    refine (Finset.sum_le_sum (fun i _=>hPt i j)).trans ?_
    rw [←Finset.mul_sum]
    simp_rw [dist_comm _ (a j)]
    exact (mul_le_mul_of_nonneg_left (rawTopNativeGaugeCellShell432 N M step.L step.hL hNM (γ/2) (by linarith) (a j)) hC).trans_eq (by unfold K0;ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0InverseWeightedRowsCols432
