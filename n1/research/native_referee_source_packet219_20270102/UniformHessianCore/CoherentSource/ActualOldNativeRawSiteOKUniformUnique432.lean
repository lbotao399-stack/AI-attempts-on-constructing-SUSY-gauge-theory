import ActualOldNativeRawUniformRootedUnique432
import ActualOldNativeRawBasedMinUnique432
import ActualOldNativeRawPairReverse432
import ActualOldNativeRawBasedPhysicalBankNorm432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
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
set_option maxHeartbeats 1500000 in
theorem actualOldNativeSharedRawRootedUniformUnique432(U:Config N.val)(y:Site M.val)(σ:FrameOrder)
    (ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε)
    (hsmall:3*ε<1)(hBsmall:actualOldNativeUniformLogBound432 ε<Real.pi)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) 0 z-frameH0‖≤(1/2:ℝ))
    (h k:I→SU2)(hr:h T.r0=1)(kr:k T.r0=1)
    (hh:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)
    (hk:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q):h=k:=by
  let P:=fun i:I=>rawRoot432 G U y i σ
  let hB:=fun i:I=>h i*(P i)⁻¹
  let kB:=fun i:I=>k i*(P i)⁻¹
  have hRoot:P T.r0=1:=actualOldNativeSharedRawRootTransportOne432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y σ
  have hrB:hB T.r0=1:=by simp [hB,hr,hRoot]
  have krB:kB T.r0=1:=by simp [kB,kr,hRoot]
  let Wb:=actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ)
  have hCost:∀f:I→SU2,totalCost Wb (fun _=>1/24) (fun i=>f i*(P i)⁻¹)=
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f:=
    actualOldNativeRawBasedCost432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y σ
  have hb:∀f:I→SU2,totalCost Wb (fun _=>1/24) hB≤totalCost Wb (fun _=>1/24) f:=by
    intro f
    let fR:=fun i:I=>f i*P i
    have he:(fun i=>fR i*(P i)⁻¹)=f:=by funext i; simp [fR]
    calc
      totalCost Wb (fun _=>1/24) hB=totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h:=hCost h
      _≤totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) fR:=hh fR
      _=totalCost Wb (fun _=>1/24) f:=by
        exact (hCost fR).symm.trans (congrArg (totalCost Wb (fun _=>1/24)) he)
  have kb:∀f:I→SU2,totalCost Wb (fun _=>1/24) kB≤totalCost Wb (fun _=>1/24) f:=by
    intro f
    let fR:=fun i:I=>f i*P i
    have he:(fun i=>fR i*(P i)⁻¹)=f:=by funext i; simp [fR]
    calc
      totalCost Wb (fun _=>1/24) kB=totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k:=hCost k
      _≤totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) fR:=hk fR
      _=totalCost Wb (fun _=>1/24) f:=by
        exact (hCost fR).symm.trans (congrArg (totalCost Wb (fun _=>1/24)) he)
  let rev:=actualOldNativeRawReverseOrderEquiv432
  have hRev:∀i j o,Wb j i (rev o)=(Wb i j o)⁻¹:=by
    intro i j o
    simp_rw [Wb,actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have hSelf:∀i o,Wb i i o=1:=by
    intro i o
    simp_rw [Wb,actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have he:=actualOldNativeBasedRootedUniformUnique432 U (fineCenter step.L step.hL hNM y) T.lift σ T.r0 ε hε
    hsmall hBsmall rev hRev hSelf hW s hs hbox hH hB kB hrB krB hb kb
  funext i
  exact mul_right_cancel (congrFun he i)

/- The original rawSiteOK event itself supplies the based weak bank,
with one δF chosen before the roster and volume. -/
set_option maxHeartbeats 1500000 in
theorem actualOldNativeRawSiteOKUniformUnique432(U:Config N.val)(y:Site M.val)
    (hδF:0≤δF)(ρ:ℝ)(hερ:δF<ρ)(hsmall:3*δF<1)
    (hBρ:actualOldNativeUniformLogBound432 δF<ρ)
    (hBπ:actualOldNativeUniformLogBound432 δF<Real.pi)
    (hcap:∀A:ActualOldBasedMatrixBank432 I,∀z:FrameVec I,
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)
    (hOK:rawSiteOK432 G U y)
    (h k:I→SU2)(hr:h T.r0=1)(kr:k T.r0=1)
    (hh:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)
    (hk:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q):h=k:=by
  let r:=fineCenter step.L step.hL hNM y
  let σ:=T.order y
  have hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r T.lift σ) i j o)≤δF:=by
    intro i j o
    rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o σ]
    exact (hOK i j o σ).le
  let s:Set (FrameVec I):=Metric.closedBall 0 (actualOldNativeUniformLogBound432 δF)
  have hb:0≤actualOldNativeUniformLogBound432 δF:=actualOldNativeUniformLogBoundNonneg432 δF hδF
  have hs:Convex ℝ s:=convex_closedBall _ _
  have hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 δF)→z∈s:=by
    intro z hz
    change dist z 0≤actualOldNativeUniformLogBound432 δF
    rw [dist_zero_right,pi_norm_le_iff_of_nonneg hb]
    exact hz
  have hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable r T.lift σ) 0 z-frameH0‖≤1/2:=by
    intro z hz
    have hzn:‖z‖≤actualOldNativeUniformLogBound432 δF:=by simpa [s,Metric.mem_closedBall,dist_zero_right] using hz
    have hA:=actualOldBasedPhysicalBankNorm432 U r T.lift σ δF hδF hW
    have hh:=hcap (fun x u o i j=>actualFramePairMatrix U (actualOrderedFrameTable r T.lift σ) 0 x u o i j) z
      (hA.trans_lt hερ) (hzn.trans_lt hBρ)
    rw [actualOldBasedJacobianPhysical432] at hh
    exact hh
  exact actualOldNativeSharedRawRootedUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U y σ δF hδF hW hsmall hBπ s hs hbox hH h k hr kr hh hk
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteOKUniformUnique432
