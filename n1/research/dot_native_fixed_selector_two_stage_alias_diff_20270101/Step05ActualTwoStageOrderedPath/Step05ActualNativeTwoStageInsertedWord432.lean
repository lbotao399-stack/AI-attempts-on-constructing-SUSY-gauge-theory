import Step05ActualNativeTwoStageInsertedFactor432
import Step05ActualNativeInsertedPathUniformOrder432

/-! Exact physical two-stage inserted ordered word. The literal list
of every stored occurrence is expanded to three true matrix factors
(two compact exps and one background unitary). Its uniform K-jet
cost is (3 length D_K)^k before all periods, including DQ's extra
fine derivative. No commutation or exp(a+b) replacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeAdjointPathLipschitz851
open XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "Y"=>X×X

theorem rawTopNativeOrderedFunctionProductAppend432{E A:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedRing A][NormedAlgebra ℝ A][NormOneClass A](fs gs:List (E→A))(x:E):
    rawTopNativeOrderedFunctionProduct432 (fs++gs) x=rawTopNativeOrderedFunctionProduct432 fs x*rawTopNativeOrderedFunctionProduct432 gs x:=by
  simp only [rawTopNativeOrderedFunctionProduct432,List.map_append,List.prod_append]

def rawTopNativeTwoStageWordMatrix432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n)):Y→Mat2:=
  rawTopNativeOrderedFunctionProduct432 (ds.flatMap (rawTopNativeTwoStageFactorList432 U))

theorem rawTopNativeTwoStageWordListLength432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n)):
    (ds.flatMap (rawTopNativeTwoStageFactorList432 U)).length=3*ds.length:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>simp [List.flatMap_cons,rawTopNativeTwoStageFactorListLength432,ih,Nat.mul_add,Nat.add_comm]

theorem rawTopNativeTwoStageWordMatrixGroup432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n))(p:Y):
    rawTopNativeTwoStageWordMatrix432 U ds p=
      fundamental ((ds.map (fun d=>rawTopNativeInsertedDescriptorGroup432 (actualOldPhysicalInsertedField432 U p.1) d p.2)).prod):=by
  induction ds with
  | nil=>exact fund_one.symm
  | cons d ds ih=>
    unfold rawTopNativeTwoStageWordMatrix432
    rw [List.flatMap_cons,rawTopNativeOrderedFunctionProductAppend432]
    change rawTopNativeOrderedFunctionProduct432 (rawTopNativeTwoStageFactorList432 U d) p*
        rawTopNativeTwoStageWordMatrix432 U ds p=
      fundamental (rawTopNativeInsertedDescriptorGroup432 (actualOldPhysicalInsertedField432 U p.1) d p.2*
        ((ds.map (fun d=>rawTopNativeInsertedDescriptorGroup432 (actualOldPhysicalInsertedField432 U p.1) d p.2)).prod))
    rw [ih,fund_mul,rawTopNativeTwoStageFactorExact432]
    congr 1
    unfold rawTopNativeInsertedDescriptorGroup432 rawTopNativeTwoStageInsertedField432
    by_cases h:d.2 <;>simp [h]

theorem rawTopNativeTwoStageWordMatrixAppend432(U:Config n)(ds dt:List (RawTopNativePhysicalDescriptor432 n))(p:Y):
    rawTopNativeTwoStageWordMatrix432 U (ds++dt) p=rawTopNativeTwoStageWordMatrix432 U ds p*rawTopNativeTwoStageWordMatrix432 U dt p:=by
  unfold rawTopNativeTwoStageWordMatrix432
  rw [List.flatMap_append,rawTopNativeOrderedFunctionProductAppend432]

theorem rawTopNativeTwoStagePathMatrixExact432(U:Config n)(x:Site n)(p:List Step)(a:Y):
    rawTopNativeTwoStageWordMatrix432 U (rawTopNativePathDescriptors432 x p) a=
      actualFramePathMatrix (actualOldPhysicalInsertedField432 U a.1) a.2 x p:=by
  rw [rawTopNativeTwoStageWordMatrixGroup432,rawTopNativeInsertedPathGroupRead432,
    ←actualOldRawFramePathGroupAtZero432,actualOldPhysicalPathGroupInsertion432,actualFramePathGroupRead432]

theorem rawTopNativeTwoStageWordSmooth432(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n)):
    ContDiff ℝ ⊤ (rawTopNativeTwoStageWordMatrix432 U ds):=by
  unfold rawTopNativeTwoStageWordMatrix432
  apply rawTopNativeOrderedFunctionProductSmoothTop432
  intro f hf
  obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp hf
  unfold rawTopNativeTwoStageFactorList432 at hd
  split at hd <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  · rcases hd with rfl|rfl|rfl
    · exact rawTopNativeTwoStageColorSmooth432 _ _ _
    · exact rawTopNativeTwoStageColorSmooth432 _ _ _
    · exact contDiff_const
  · rcases hd with rfl|rfl|rfl
    · exact contDiff_const
    · exact rawTopNativeTwoStageColorSmooth432 _ _ _
    · exact rawTopNativeTwoStageColorSmooth432 _ _ _

theorem rawTopNativeTwoStageWordUniformOrder432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(n:ℕ)[NeZero n],∀(U:Config n)(ds:List (RawTopNativePhysicalDescriptor432 n))(p:ActualFrameInput n×ActualFrameInput n),
    ‖p‖≤1→∀ k : ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeTwoStageWordMatrix432 U ds) p‖≤((3*ds.length:ℕ):ℝ)^k*D^k:=by
  obtain ⟨D,hD,hColor⟩:=rawTopNativeTwoStageColorUniformOrder432 K
  refine ⟨D,hD,?_⟩
  intro n _ U ds p hp k hk
  let fs:=ds.flatMap (rawTopNativeTwoStageFactorList432 U)
  have hConst(v:SU2)(j:ℕ):‖iteratedFDeriv ℝ j (fun _:ActualFrameInput n×ActualFrameInput n=>fundamental v) p‖≤D^j:=by
    by_cases h:j=0
    · subst j;rw [norm_iteratedFDeriv_zero,fund_norm_one,pow_zero]
    · rw [iteratedFDeriv_const_of_ne h]; simp only [Pi.zero_apply,norm_zero]; positivity
  have hf:∀f∈fs,ContDiff ℝ K f:=by
    intro f hf
    obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp hf
    unfold rawTopNativeTwoStageFactorList432 at hd
    split at hd <;>simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    · rcases hd with rfl|rfl|rfl
      · exact (rawTopNativeTwoStageColorSmooth432 _ _ _).of_le (by simp)
      · exact (rawTopNativeTwoStageColorSmooth432 _ _ _).of_le (by simp)
      · exact contDiff_const
    · rcases hd with rfl|rfl|rfl
      · exact contDiff_const
      · exact (rawTopNativeTwoStageColorSmooth432 _ _ _).of_le (by simp)
      · exact (rawTopNativeTwoStageColorSmooth432 _ _ _).of_le (by simp)
  have hCap:∀f∈fs,∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j f p‖≤D^j:=by
    intro f hf j hj
    obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp hf
    unfold rawTopNativeTwoStageFactorList432 at hd
    split at hd <;>simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    · rcases hd with rfl|rfl|rfl
      · exact hColor n d.1 true true p hp j hj
      · exact hColor n d.1 true false p hp j hj
      · exact hConst (U d.1) j
    · rcases hd with rfl|rfl|rfl
      · exact hConst ((U d.1)⁻¹) j
      · exact hColor n d.1 false false p hp j hj
      · exact hColor n d.1 false true p hp j hj
  have h:=rawTopNativeOrderedProductDerivativePriceOrder432 K fs p D (by linarith) hf hCap k hk
  have he:fs.length=3*ds.length:=rawTopNativeTwoStageWordListLength432 U ds
  rw [he,mul_pow] at h
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStagePathMatrixExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageWordUniformOrder432
