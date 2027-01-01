import Step05ActualNativePhysicalPathDerivative432
import Step05ActualNativeLocalSmoothSeries432

/-! The exact actual covariant curvature leaf has a smooth
multivariate real germ. Its genuine ordered physical occurrence
list has length 2|p| +4, so the fixed derivative price is polynomial,
then absorbed by the original exponentially weighted ell cover.
No artificial local smooth function replacing the original leaf. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

def rawTopNativeCovFaceDescriptors432(x:Site n)(p:List Step)(i j:Fin 4):
    List (RawTopNativePhysicalDescriptor432 n):=
  let ds:=rawTopNativePathDescriptors432 x p
  ds++rawTopNativePathDescriptors432 (endSigned x p) (rawTopPhysicalFaceRoute432 i j)++
    rawTopNativeReverseDescriptors432 ds

theorem rawTopNativeCovFaceDescriptorsLength432(x:Site n)(p:List Step)(i j:Fin 4):
    (rawTopNativeCovFaceDescriptors432 x p i j).length=2*p.length+4:=by
  simp [rawTopNativeCovFaceDescriptors432,rawTopNativePathDescriptorLength432,
    rawTopNativeReverseDescriptorLength432,rawTopPhysicalFaceRoute432]
  omega

theorem rawTopNativeCovFaceDescriptorsRead432(A:V)(x:Site n)(p:List Step)(i j:Fin 4):
    rawTopNativeDescriptorProduct432 (rawTopNativeCovFaceDescriptors432 x p i j) A=
      rawTopNativePhysicalCovFaceGroup432 (rawTopPhysicalRealFrame432 A 1) x p i j:=by
  unfold rawTopNativeCovFaceDescriptors432 rawTopNativePhysicalCovFaceGroup432
  simp_rw [rawTopNativeDescriptorProductAppend432,rawTopNativeReverseDescriptorProduct432,
    rawTopNativePathDescriptorProduct432,rawTopPhysicalFacePathGroup432]

def rawTopNativePhysicalCovLeaf432(x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3)(A:V):ℝ:=
  curvature (rawTopNativePhysicalCovFaceGroup432 (rawTopPhysicalRealFrame432 A 1) x p i j) a

theorem rawTopNativePhysicalCovLeafProduct432(x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3):
    rawTopNativePhysicalCovLeaf432 x p i j a=
      rawTopColorCoeffCLM432 a ∘ rawTopNativeOrderedFunctionProduct432
        ((rawTopNativeCovFaceDescriptors432 x p i j).map rawTopNativePhysicalDescriptorFactor432):=by
  funext A
  unfold rawTopNativePhysicalCovLeaf432 curvature
  simp only [Function.comp_apply]
  rw [←rawTopNativeCovFaceDescriptorsRead432,rawTopNativeDescriptorProductMatrix432]
  rfl

theorem rawTopNativePhysicalCovLeafDerivative432(D:ℝ)(hD:1≤D)
    (hB:∀d:RawTopNativePhysicalDescriptor432 n,∀k:ℕ,k≤3→∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k (rawTopNativePhysicalDescriptorFactor432 d) A‖≤D^k)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3):
    ContDiff ℝ 3 (rawTopNativePhysicalCovLeaf432 x p i j a)∧
      ∀k:ℕ,k≤3→∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k (rawTopNativePhysicalCovLeaf432 x p i j a) A‖≤
        ‖rawTopColorCoeffCLM432 a‖*(((2*p.length+4:ℕ):ℝ)*D)^k:=by
  let fs:List (V→Mat2):=(rawTopNativeCovFaceDescriptors432 x p i j).map rawTopNativePhysicalDescriptorFactor432
  have hfs:∀f∈fs,ContDiff ℝ 3 f:=by
    intro f hf
    obtain ⟨d,_,rfl⟩:=List.mem_map.mp hf
    exact (rawTopNativePhysicalDescriptorSmooth432 d).of_le (by simp)
  have hp:=rawTopNativeOrderedFunctionProductContDiff432 fs hfs
  rw [rawTopNativePhysicalCovLeafProduct432]
  refine ⟨(rawTopColorCoeffCLM432 a).contDiff.comp hp,?_⟩
  intro k hk A hA
  rw [(rawTopColorCoeffCLM432 a).iteratedFDeriv_comp_left hp.contDiffAt (by exact_mod_cast hk)]
  refine ((rawTopColorCoeffCLM432 a).norm_compContinuousMultilinearMap_le _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hfsB:∀f∈fs,∀k:ℕ,k≤3→‖iteratedFDeriv ℝ k f A‖≤D^k:=by
    intro f hf k hk
    obtain ⟨d,_,rfl⟩:=List.mem_map.mp hf
    exact hB d k hk A hA
  have hh:=rawTopNativeOrderedProductDerivativePrice432 fs A D (by linarith) hfs hfsB k hk
  simpa only [fs,List.length_map,rawTopNativeCovFaceDescriptorsLength432] using hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovLeafDerivative432
