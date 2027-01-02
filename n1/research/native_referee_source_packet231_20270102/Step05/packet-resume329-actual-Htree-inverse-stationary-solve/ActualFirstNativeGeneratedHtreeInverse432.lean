import ActualFirstNativeGeneratedHtreeSpectral432
import ActualFirstNativeRawActiveShell432
import OriginalActualResolventExponential851

/-! Actual first generated Htree inverse: positive-rate exponential
entry bound and weighted row/column caps, on the literal active raw
physical matrix with actual preperiod lower/upper. Constants depend
only on L,P,κ,ρ; actual registered patch, eventual period and allowed
tree tags are retained, no supplied inverse. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualResolventExponential851 XuGap.ActualPrincipalWeightedDefect851
  XuGap.ActualPrincipalPathPower851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance (F:ActualAuxiliaryForestPaths (N*2).val):DecidableEq ↥(actualFirstNativeTreeActive432 N F):=Classical.decEq _

theorem actualFirstNativeGeneratedHtreeInverseExp432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (P:ℕ)(hPeriod:2*actualFirstNativeFloorRadius432 L P (24*L+5)<(N*2).val)
    (hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(hκ:0<κ)(ρ:ℝ)(hρ:0<ρ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let A:=actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F
    let m:=actualFirstNativeGeneratedHtreeLower432 L P κ
    let B:=actualFirstNativeHtreeWeightBudget432 L P κ ρ
    let U:=B+2
    let W:=1+B/U
    let q:=(U-m)/U
    let γ:=splitRate ρ W q
    let C:=U⁻¹*splitConstant ρ W q
    0<γ∧0≤C∧∀i j:↥(actualFirstNativeTreeActive432 N F),
      |A⁻¹ i j|≤C*Real.exp (-γ*dist (toNativeSite i.val.1.1) (toNativeSite j.val.1.1)):=by
  classical
  intro F A m B U W q γ C
  let a:=fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1
  have h0:=actualFirstNativeHtreeFloorConstantNonneg432 L P κ
  have hm:0<m:=by unfold m actualFirstNativeGeneratedHtreeLower432;positivity
  have hm1:m≤1:=by unfold m actualFirstNativeGeneratedHtreeLower432;exact inv_le_one_of_one_le₀ (by linarith)
  have hB:0≤B:=by unfold B actualFirstNativeHtreeWeightBudget432;positivity
  have hU:m<U:=by dsimp [U];linarith
  have hU0:0<U:=hm.trans hU
  have hW:1≤W:=by dsimp [W];linarith [div_nonneg hB hU0.le]
  have hq:0<q:=by unfold q;exact div_pos (by linarith) hU0
  have hq1:q<1:=by unfold q;exact (div_lt_one hU0).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive ρ W q hρ hW hq hq1
  obtain ⟨hF,hceil⟩:=actualFirstNativeGeneratedHtreeSpectral432 N M L J hL hNM cutF cutN S hardTag midTag P hPeriod hPatch κ hκ ρ hρ.le
  have hCap:=actualFirstNativeHtreeWeightedCap432 N M L J hL hNM cutF cutN S F P hPatch κ ρ hρ.le
  change rawTopNativeRectCap432 a a ρ A B at hCap
  have hRow:∀i,∑j,weightAbs (fun i j=>dist (a i) (a j)) ρ A i j≤B:=by simpa only [weightAbs,rawTopNativeRectWeight432,mul_comm] using hCap.2.1
  have hPrice:∀i j:↥(actualFirstNativeTreeActive432 N F),|A⁻¹ i j|≤C*Real.exp (-γ*dist (a i) (a j)):=by
    intro i j
    letI : Nonempty ↥(actualFirstNativeTreeActive432 N F) := ⟨i⟩
    have h:=actualResolventUniformExp A m U 0 hm hU (by norm_num) hF hceil
      (fun i j=>dist (a i) (a j)) ρ B hρ hB (fun _=>dist_self _) (fun _ _=>dist_nonneg) (fun _ _ _=>dist_triangle _ _ _) hRow i j
    simpa only [zero_smul,add_zero] using h
  have hC:0≤C:=by
    unfold C
    -- splitConstant is the explicit positive two-tail prefactor, not a supplied norm
    have hlog:0≤Real.log W:=Real.log_nonneg hW
    have hα:0≤splitAlpha ρ W:=div_nonneg hρ.le (by linarith)
    have hW0:0≤W:=by linarith
    have hq0:0<1-q:=by linarith
    unfold splitConstant
    positivity
  exact ⟨hγ,hC,hPrice⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedHtreeInverseExp432

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualResolventExponential851 XuGap.ActualPrincipalWeightedDefect851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance (F:ActualAuxiliaryForestPaths (N*2).val):DecidableEq ↥(actualFirstNativeTreeActive432 N F):=Classical.decEq _

theorem actualFirstNativeGeneratedHtreeInverseWeighted432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (P:ℕ)(hPeriod:2*actualFirstNativeFloorRadius432 L P (24*L+5)<(N*2).val)
    (hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(hκ:0<κ)(ρ:ℝ)(hρ:0<ρ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let A:=actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F
    let m:=actualFirstNativeGeneratedHtreeLower432 L P κ
    let B:=actualFirstNativeHtreeWeightBudget432 L P κ ρ
    let U:=B+2
    let W:=1+B/U
    let q:=(U-m)/U
    let γ:=splitRate ρ W q
    let C:=U⁻¹*splitConstant ρ W q
    0<γ∧rawTopNativeRectCap432
      (fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1)
      (fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1)
      (γ/2) A⁻¹ (C*actualFirstNativeRawShellConstant432 (γ/2)):=by
  intro F A m B U W q γ C
  obtain ⟨hγ,hC,hInv⟩:=actualFirstNativeGeneratedHtreeInverseExp432 N M L J hL hNM cutF cutN S hardTag midTag P hPeriod hPatch κ hκ ρ hρ
  change ∀i j:↥(actualFirstNativeTreeActive432 N F),|A⁻¹ i j|≤C*Real.exp (-γ*dist (toNativeSite i.val.1.1) (toNativeSite j.val.1.1)) at hInv
  let a:=fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1
  have hPt(i j:↥(actualFirstNativeTreeActive432 N F)):rawTopNativeRectWeight432 a a (γ/2) A⁻¹ i j≤C*Real.exp (-(γ/2)*dist (a i) (a j)):=by
    unfold rawTopNativeRectWeight432
    refine (mul_le_mul_of_nonneg_left (hInv i j) (Real.exp_nonneg _)).trans_eq ?_
    rw [show Real.exp (γ/2*dist (a i) (a j))*(C*Real.exp (-γ*dist (a i) (a j)))=
        C*(Real.exp (γ/2*dist (a i) (a j))*Real.exp (-γ*dist (a i) (a j))) by ring,
        ←Real.exp_add]
    congr 1
    ring
  refine ⟨hγ,?_,?_,?_⟩
  · exact mul_nonneg hC (tsum_nonneg (fun _=>by positivity))
  · intro i
    refine (Finset.sum_le_sum (fun j _=>hPt i j)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (actualFirstNativeRawActiveShell432 N F i.val.1.1 (γ/2) (by linarith)) hC
  · intro j
    refine (Finset.sum_le_sum (fun i _=>hPt i j)).trans ?_
    rw [←Finset.mul_sum]
    simp_rw [dist_comm _ (a j)]
    exact mul_le_mul_of_nonneg_left (actualFirstNativeRawActiveShell432 N F j.val.1.1 (γ/2) (by linarith)) hC
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedHtreeInverseWeighted432
