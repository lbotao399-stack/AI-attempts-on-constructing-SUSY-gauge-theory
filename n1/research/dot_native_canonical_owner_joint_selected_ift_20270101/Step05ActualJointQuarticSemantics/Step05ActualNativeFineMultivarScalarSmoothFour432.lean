import Step05ActualNativeFineMultivarScalarSmooth432
import Step05ActualNativePhysicalEllMultivarSmoothFour432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val

theorem rawTopNativePhysicalChordMultivarSmoothFour432(x:Site N.val)(i j:Fin 4):
    ContDiff ℝ 4 (fun A:V=>chord (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A 1) x i j)^2):=by
  let fs:= (rawTopNativePathDescriptors432 x (rawTopPhysicalFaceRoute432 i j)).map rawTopNativePhysicalDescriptorFactor432
  have hfs:∀f∈fs,ContDiff ℝ 4 f:=by
    intro f hf
    obtain ⟨d,_,rfl⟩:=List.mem_map.mp hf
    exact (rawTopNativePhysicalDescriptorSmooth432 d).of_le (by simp)
  have he:(fun A:V=>chord (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A 1) x i j)^2)=
      fun A=>2-2*rawTopScalarPartCLM432 (rawTopNativeOrderedFunctionProduct432 fs A):=by
    funext A
    rw [chord_sq,←rawTopPhysicalFacePathGroup432,←rawTopNativePathDescriptorProduct432,
      rawTopNativeDescriptorProductMatrix432]
    rfl
  rw [he]
  apply contDiff_const.sub
  exact ContDiff.const_smul (2:ℝ) (rawTopScalarPartCLM432.contDiff.comp
    (rawTopNativeOrderedFunctionProductContDiffFour432 fs hfs))

theorem rawTopNativePhysicalFineMultivarSmoothFour432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row):
    ContDiffAt ℝ 4 (fun A:V=>rawTopNativePhysicalFineGroupScalar432 N steps row (rawTopPhysicalRealFrame432 A 1)) 0:=by
  unfold rawTopNativePhysicalFineGroupScalar432
  apply ContDiffAt.sum
  intro x _
  apply ContDiffAt.sum
  intro p _
  apply ContDiffAt.add
  · exact ContDiffAt.const_smul row.cdfine ((rawTopNativePhysicalChordMultivarSmoothFour432 N x (orderedFaceAxis p 0) (orderedFaceAxis p 1)).contDiffAt.div_const 2)
  · apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro a _
    exact (rawTopNativeActualEllMultivarSmoothFour432 N J steps hA hJ κmin hmin hκ row hRow x p a).pow 2

theorem rawTopNativeSignedFineMultivarSmoothFour432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:RawTopOrdinaryCoordinate432 N):
    ContDiffAt ℝ 4 (fun A:V=>rawTopNativeSignedFineGroupScalar432 N steps row cut center (rawTopPhysicalRealFrame432 A 1)) 0:=by
  unfold rawTopNativeSignedFineGroupScalar432
  simp_rw [rawTopNativeSignedConfigRealRead432]
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro h _
  let L:=rawTopNativeSignedFinePotentialCLM432 N cut center h
  have hF:=rawTopNativePhysicalFineMultivarSmoothFour432 N J steps hA hJ κmin hmin hκ row hRow
  have hF':ContDiffAt ℝ 4 (fun A:V=>rawTopNativePhysicalFineGroupScalar432 N steps row (rawTopPhysicalRealFrame432 A 1)) (L 0):=by simpa using hF
  exact hF'.comp 0 L.contDiff.contDiffAt

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineMultivarSmoothFour432
