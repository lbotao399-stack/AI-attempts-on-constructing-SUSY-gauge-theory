import Step05ActualNativeInsertedFactorUniformOrder432
import Step05ActualNativeProductDerivativeOrder432
import ActualOldNativeRawBasedMinUnique432

/-! True original ordered signed physical path under arbitrary
background U and exact left-trivialized insertion. Derivative
prices through every fixed finite order K retain all occurrences
and cost (length D_K)^k, independent of period and U. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix.Norms.L2Operator BigOperators ContDiff Topology
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n

def rawTopNativeInsertedDescriptorGroup432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n)(a:X):SU2:=
  if d.2 then actualOldPhysicalInsertedField432 U a d.1 else (actualOldPhysicalInsertedField432 U a d.1)⁻¹

def rawTopNativeInsertedWordMatrix432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n)):X→Mat2:=
  rawTopNativeOrderedFunctionProduct432 (ds.map (rawTopNativeInsertedDescriptorFactor432 U))

theorem rawTopNativeInsertedWordMatrixGroup432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n))(a:X):
    rawTopNativeInsertedWordMatrix432 U ds a=fundamental ((ds.map (fun d=>rawTopNativeInsertedDescriptorGroup432 U d a)).prod):=by
  induction ds with
  | nil=>exact fund_one.symm
  | cons d ds ih=>
    change rawTopNativeInsertedDescriptorFactor432 U d a*rawTopNativeInsertedWordMatrix432 U ds a=
      fundamental (rawTopNativeInsertedDescriptorGroup432 U d a*((ds.map (fun d=>rawTopNativeInsertedDescriptorGroup432 U d a)).prod))
    rw [ih,fund_mul]
    congr 1
    unfold rawTopNativeInsertedDescriptorFactor432 rawTopNativeInsertedDescriptorGroup432
    by_cases h:d.2 <;>simp [h]

theorem rawTopNativeInsertedWordMatrixAppend432(U:Config n)(ds dt:List (RawTopNativePhysicalDescriptor432 n))(a:X):
    rawTopNativeInsertedWordMatrix432 U (ds++dt) a=rawTopNativeInsertedWordMatrix432 U ds a*rawTopNativeInsertedWordMatrix432 U dt a:=by
  rw [rawTopNativeInsertedWordMatrixGroup432,rawTopNativeInsertedWordMatrixGroup432,rawTopNativeInsertedWordMatrixGroup432,List.map_append,List.prod_append,fund_mul]

theorem rawTopNativeInsertedPathGroupRead432(U:Config n)(x:Site n)(p:List Step)(a:X):
    ((rawTopNativePathDescriptors432 x p).map (fun d=>rawTopNativeInsertedDescriptorGroup432 U d a)).prod=
      signedTransport (actualOldPhysicalInsertedField432 U a) x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change rawTopNativeInsertedDescriptorGroup432 U (rawTopNativeStepDescriptor432 x s) a*
      ((rawTopNativePathDescriptors432 (stepEnd x s) p).map (fun d=>rawTopNativeInsertedDescriptorGroup432 U d a)).prod=_
    rw [ih]
    cases s <;>rfl

theorem rawTopNativeInsertedPathMatrixExact432(U:Config n)(x:Site n)(p:List Step)(a:X):
    rawTopNativeInsertedWordMatrix432 U (rawTopNativePathDescriptors432 x p) a=actualFramePathMatrix U a x p:=by
  rw [rawTopNativeInsertedWordMatrixGroup432,rawTopNativeInsertedPathGroupRead432,
    ←actualOldRawFramePathGroupAtZero432,actualOldPhysicalPathGroupInsertion432,actualFramePathGroupRead432]

theorem rawTopNativeOrderedFunctionProductSmoothTop432{E B:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedRing B][NormedAlgebra ℝ B][NormOneClass B](fs:List (E→B))
    (hf:∀f∈fs,ContDiff ℝ ⊤ f):ContDiff ℝ ⊤ (rawTopNativeOrderedFunctionProduct432 fs):=by
  induction fs with
  | nil=>exact contDiff_const
  | cons f fs ih=>
    exact (hf f (by simp)).mul (ih (fun g hg=>hf g (by simp [hg])))

theorem rawTopNativeInsertedWordSmooth432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n)):
    ContDiff ℝ ⊤ (rawTopNativeInsertedWordMatrix432 U ds):=by
  unfold rawTopNativeInsertedWordMatrix432
  apply rawTopNativeOrderedFunctionProductSmoothTop432
  intro f hf
  obtain ⟨d,_,rfl⟩:=List.mem_map.mp hf
  exact rawTopNativeInsertedDescriptorSmooth432 U d

theorem rawTopNativeInsertedWordUniformOrder432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(n:ℕ)[NeZero n],∀(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n))(a:ActualFrameInput n),
      ‖a‖≤1→∀ k : ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeInsertedWordMatrix432 U ds) a‖≤((ds.length:ℝ)*D)^k:=by
  obtain ⟨D,hD,hFactor⟩:=rawTopNativeInsertedDescriptorUniformOrder432 K
  refine ⟨D,hD,?_⟩
  intro n _ U ds a ha k hk
  let fs:=ds.map (rawTopNativeInsertedDescriptorFactor432 U)
  have hf:∀f∈fs,ContDiff ℝ K f:=by
    intro f hf
    obtain ⟨d,_,rfl⟩:=List.mem_map.mp hf
    exact (rawTopNativeInsertedDescriptorSmooth432 U d).of_le (by simp)
  have hCap:∀f∈fs,∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j f a‖≤D^j:=by
    intro f hf j hj
    obtain ⟨d,_,rfl⟩:=List.mem_map.mp hf
    exact hFactor n U d a ha j hj
  have h:=rawTopNativeOrderedProductDerivativePriceOrder432 K fs a D (by linarith) hf hCap k hk
  simpa only [fs,List.length_map,rawTopNativeInsertedWordMatrix432] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeInsertedPathMatrixExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeInsertedWordUniformOrder432
