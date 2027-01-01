import Step05ActualNativeX0WeightedSupport432
import Step05ActualNativeJointCellShell432
import Step05ActualNativeX0UniformEnergy432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance x0WeightCapMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeX0WeightedRowsCols432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)(S:ℕ)
    (hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (ρ:ℝ)(hρ:0≤ρ):
    let a:=rawTopNativeFineGaugeAnchor432 N M step.L
    let b:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let X0:=rawTopOriginalX0432 N M G rad step
    let BX:=3*((Fintype.card I:ℝ)+(1+(Fintype.card I:ℝ))*(Fintype.card I:ℝ)*(K:ℝ)^2)
    let C:=Real.sqrt BX *Real.exp ((ρ+1)*(S+K:ℝ))
    (∀q:RawTopOriginalGaugeSite432 N,∑j:RawTopOriginalJointTangent432 N M,rawTopNativeRectWeight432 a b ρ X0 q j≤
       C*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant 1))∧
    (∀j:RawTopOriginalJointTangent432 N M,∑q:RawTopOriginalGaugeSite432 N,rawTopNativeRectWeight432 a b ρ X0 q j≤
       C*(3*(step.L:ℝ)^4*nativeShellConstant 1)):=by
  classical
  intro a b X0 BX C
  have hC:0≤C:=by unfold C;positivity
  have hEntry(q:RawTopOriginalGaugeSite432 N)(j:RawTopOriginalJointTangent432 N M):|X0 q j|≤Real.sqrt BX:=by
    let p:Y:=Pi.single j 1
    have hE:=rawTopNativeX0UniformEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen hParent p
    have hp:rawTopNativeSqEnergy432 p=1:=by
      unfold rawTopNativeSqEnergy432 p
      simp [Pi.single_apply]
    rw [hp,mul_one] at hE
    have hq:(X0*ᵥp) q=X0 q j:=by simp [Matrix.mulVec,dotProduct,p,Pi.single_apply]
    have hSq:|X0 q j|^2≤BX:=by
      rw [sq_abs,←hq]
      exact (Finset.single_le_sum (fun x _=>sq_nonneg ((X0*ᵥp) x)) (Finset.mem_univ q)).trans hE
    exact (Real.le_sqrt (abs_nonneg _) (by unfold BX;positivity)).2 hSq
  have hPoint(q:RawTopOriginalGaugeSite432 N)(j:RawTopOriginalJointTangent432 N M):rawTopNativeRectWeight432 a b ρ X0 q j≤C*Real.exp (-dist (a q) (b j)):=by
    by_cases hd:dist (a q) (b j)≤(S+K:ℝ)
    · have he:ρ*dist (a q) (b j)≤(ρ+1)*(S+K:ℝ)-dist (a q) (b j):=by nlinarith [mul_nonneg hρ (sub_nonneg.mpr hd)]
      unfold rawTopNativeRectWeight432 C
      calc
        _≤Real.exp (ρ*dist (a q) (b j))*Real.sqrt BX:=
          mul_le_mul_of_nonneg_left (hEntry q j) (Real.exp_nonneg _)
        _≤Real.exp ((ρ+1)*(S+K:ℝ)-dist (a q) (b j))*Real.sqrt BX:=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (Real.sqrt_nonneg _)
        _=_:=by
          rw [sub_eq_add_neg,Real.exp_add]
          ring
    · have hzero:X0 q j=0:=rawTopNativeX0WeightedSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen S hSite q j
        (by simpa using lt_of_not_ge hd)
      simp [rawTopNativeRectWeight432,hzero,mul_nonneg hC (Real.exp_pos _).le]
  constructor
  · intro q
    refine (Finset.sum_le_sum (fun j _=>hPoint q j)).trans ?_
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    simpa using rawTopNativeJointCellShell432 (hNM:=hNM) 1 (by norm_num) (a q)
  · intro j
    refine (Finset.sum_le_sum (fun q _=>hPoint q j)).trans ?_
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    simp_rw [dist_comm _ (b j)]
    simpa using rawTopNativeGaugeCellShell432 N M step.L step.hL hNM 1 (by norm_num) (b j)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0WeightedRowsCols432
