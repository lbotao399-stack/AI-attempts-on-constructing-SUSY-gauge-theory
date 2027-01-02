import ActualFirstPhysicalFrameIFTFlatVelocity432
import Step05ActualNativeRawRootedPhysicalSmoothDirect432
import ActualOldNativeJointBasedFrameIFT432
import ActualOldFramePathEntrySmooth432

/-! Same literal actual based physical bank on a straight fine
insertion. Original ambient Y physical read and true local IFT
identify its analytic flat branch velocity with the exact B1 DQ
reference velocity. No differentiation of a discrete order or a
Borel selector, no independent measured velocity. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativePathEdit948
open scoped Matrix BigOperators ContDiff Topology
open Filter
noncomputable section
set_option maxHeartbeats 3000000
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "A0"=>ActualFrameInput N.val
local notation "U0"=>(fun (_:Link N.val)=>(1:SU2))

theorem actualFirstPhysicalPathMatrixInsertedEq432(U:Config N.val)(a:A0)(x:Site N.val)(p:List Step):
    actualFramePathMatrix (actualOldPhysicalInsertedField432 U a) 0 x p=
      actualFramePathMatrix U a x p:=by
  rw [←actualFramePathGroupRead432,←actualFramePathGroupRead432,
    ←rawTopNativeRawInsertedPathGroup432,←rawTopNativeRawInsertedPathGroup432,
    actualOldPhysicalInsertedFieldZero432]

theorem actualFirstPhysicalPairMatrixInsertedEq432(U:Config N.val)(a:A0)
    (W:ActualFramePairRoutes N.val I FrameOrder)(i j:I)(o:FrameOrder):
    actualFramePairMatrix (actualOldPhysicalInsertedField432 U a) W 0 i j o=
      actualFramePairMatrix U W a i j o:=by
  unfold actualFramePairMatrix
  simp only [actualFirstPhysicalPathMatrixInsertedEq432]

def actualFirstPhysicalBasedFlatBank432(W:ActualFramePairRoutes N.val I FrameOrder)(a:A0):F:=
  fun i j o=>actualFramePairMatrix U0 W a i j o

theorem actualFirstPhysicalBasedFlatBankZero432(W:ActualFramePairRoutes N.val I FrameOrder):
    actualFirstPhysicalBasedFlatBank432 N W 0=actualOldBasedFlatBank432:=by
  funext i j o r s
  unfold actualFirstPhysicalBasedFlatBank432 actualFramePairMatrix
  rw [show (0:A0)=(0:ℝ) • (0:A0) by simp]
  simp only [actualFrameFlatPathAtZero432,one_mul,mul_one]
  rfl

theorem actualFirstPhysicalBasedFlatBankSmooth432(W:ActualFramePairRoutes N.val I FrameOrder):
    ContDiff ℝ ⊤ (actualFirstPhysicalBasedFlatBank432 N W):=by
  have hPath(x:Site N.val)(p:List Step)(r s:Fin 2):ContDiff ℝ ⊤ (fun a:A0=>actualFramePathMatrix U0 a x p r s):=by
    simp_rw [←actualFramePathGroupRead432,←rawTopNativeRawInsertedPathGroup432]
    exact rawTopNativeRawInsertedPathEntrySmooth432 U0 x p r s
  have hEntry (i j:I)(o:FrameOrder)(r s:Fin 2):ContDiff ℝ ⊤ (fun a:A0=>actualFramePairMatrix U0 W a i j o r s):=by
    unfold actualFramePairMatrix
    apply actualOldMatrixEntryProductSmooth432
    · intro k l
      apply actualOldMatrixEntryProductSmooth432
      · exact hPath W.root (W.preliminary i)
      · exact hPath (W.site i) (W.pair i j o)
    · exact hPath (endSigned W.root (W.preliminary j)) (reverseGaugeRoute (W.preliminary j))
  exact contDiff_pi.mpr (fun i=>contDiff_pi.mpr (fun j=>contDiff_pi.mpr (fun o=>contDiff_pi.mpr (fun r=>contDiff_pi.mpr (fun s=>hEntry i j o r s)))))

theorem actualFirstBasedFlatPhysicalBranchVelocity432
    (r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(A:A0)
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hEq:∀ᶠ B in 𝓝 (actualOldBasedFlatBank432 (I:=I)),actualOldBasedFrameY432 B (ψ B)=0):
    let W:=actualOrderedFrameTable r lift σ
    HasDerivAt (fun t:ℝ=>ψ (actualFirstPhysicalBasedFlatBank432 N W (t • A)))
      (actualFirstReferenceFrameVelocity432 N U0 W 0 A) 0:=by
  let W:=actualOrderedFrameTable r lift σ
  let B:=fun t:ℝ=>actualFirstPhysicalBasedFlatBank432 N W (t • A)
  let z:=fun t:ℝ=>ψ (B t)
  have hB:ContDiffAt ℝ ⊤ B 0:=by
    have ht:ContDiff ℝ ⊤ (fun t:ℝ=>t • A):=contDiff_id.smul contDiff_const
    exact ((actualFirstPhysicalBasedFlatBankSmooth432 N W).comp ht).contDiffAt
  have hB0:B 0=actualOldBasedFlatBank432:=by
    dsimp [B]
    rw [zero_smul,actualFirstPhysicalBasedFlatBankZero432]
  have hz0:z 0=0:=by dsimp [z];rw [hB0,hψ0]
  have hz:ContDiffAt ℝ ⊤ z 0:=by
    apply ContDiffAt.comp
    · simpa only [hB0] using hψ
    · exact hB
  have ht:Tendsto B (𝓝 0) (𝓝 (actualOldBasedFlatBank432 (I:=I))):=by
    simpa only [hB0] using hB.continuousAt.tendsto
  have hY:∀ᶠ t in 𝓝 (0:ℝ),actualFrameY U0 W (t • A) (z t)=0:=by
    filter_upwards [ht.eventually hEq] with t h
    let U:=actualOldPhysicalInsertedField432 U0 (t • A)
    have hb:B t=(fun i j o=>actualFramePairMatrix U W 0 i j o):=by
      funext i j o
      exact (actualFirstPhysicalPairMatrixInsertedEq432 N U0 (t • A) W i j o).symm
    have hy:actualOldBasedFrameY432 (B t) (z t)=actualFrameY U0 W (t • A) (z t):=by
      unfold actualOldBasedFrameY432 actualFrameY
      have he:∀z':Z,actualOldBasedFrameGradient432 (B t) z'=
          actualFrameGradient U0 W (t • A) z':=by
        intro z'
        funext p
        unfold actualOldBasedFrameGradient432 actualFrameGradient
        -- same actual normalized objective with literal based bank B(t)
        have hobj:(fun v:Z=>actualOldBasedObjective432 (B t) v)=
          (fun v:Z=>actualFrameObjective U0 W (t • A) v):=by rfl
        rw [hobj]
      rw [he]
    rw [←hy]
    exact h
  exact actualFirstPhysicalFrameIFTFlatVelocity432 N W (actualOrderedFrameRouteCertificate r lift σ)
    A z hz0 (hz.differentiableAt (by simp)) hY

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalPairMatrixInsertedEq432
#print axioms Step17Source.Occupied.HardTwo.actualFirstBasedFlatPhysicalBranchVelocity432
