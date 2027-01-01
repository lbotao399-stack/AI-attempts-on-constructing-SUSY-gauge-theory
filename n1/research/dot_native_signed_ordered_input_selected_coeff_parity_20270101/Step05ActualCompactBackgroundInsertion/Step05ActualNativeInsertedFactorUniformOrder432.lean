import Step05ActualNativeFixedColorCompactOrder432
import ActualOldNativePhysicalInputInsertion432

/-! Exact original left-trivialized physical link insertion on an
arbitrary background U. Positive and negative-predecessor factors
are true unitary constant left/right multiplications of a fixed
three-color compact exp factor. Uniform all finite derivative
orders on the unit ball, independent of period and U. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "C"=>Fin 3→ℝ

def rawTopNativeInsertedColorRead432(e:Link n):X→L[ℝ]C:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun a c=>a (e,c)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

theorem rawTopNativeInsertedColorReadNorm432(e:Link n):‖rawTopNativeInsertedColorRead432 e‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro c
  exact norm_le_pi_norm a (e,c)

def rawTopNativeMat2LeftMulCLM432(U:Mat2):Mat2→L[ℝ]Mat2:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A=>U*A
    map_add':=by intro A B;exact mul_add U A B
    map_smul':=by intro r A;simp [mul_smul_comm] }

def rawTopNativeMat2RightMulCLM432(U:Mat2):Mat2→L[ℝ]Mat2:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A=>A*U
    map_add':=by intro A B;exact add_mul A B U
    map_smul':=by intro r A;simp [smul_mul_assoc] }

theorem rawTopNativeMat2LeftMulNorm432(U:Mat2)(hU:‖U‖≤1):‖rawTopNativeMat2LeftMulCLM432 U‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  change ‖U*A‖≤1*‖A‖
  exact (norm_mul_le U A).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))

theorem rawTopNativeMat2RightMulNorm432(U:Mat2)(hU:‖U‖≤1):‖rawTopNativeMat2RightMulCLM432 U‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  change ‖A*U‖≤1*‖A‖
  exact (norm_mul_le A U).trans ((mul_le_mul_of_nonneg_left hU (norm_nonneg _)).trans_eq (by ring))

def rawTopNativeInsertedDescriptorFactor432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n)(a:X):Mat2:=
  if d.2 then fundamental (actualOldPhysicalInsertedField432 U a d.1)
  else fundamental ((actualOldPhysicalInsertedField432 U a d.1)⁻¹)

def rawTopNativeInsertedDescriptorMul432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n):Mat2→L[ℝ]Mat2:=
  if d.2 then rawTopNativeMat2RightMulCLM432 (fundamental (U d.1))
  else rawTopNativeMat2LeftMulCLM432 (fundamental ((U d.1)⁻¹))

theorem rawTopNativeInsertedDescriptorMulNorm432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n):
    ‖rawTopNativeInsertedDescriptorMul432 U d‖≤1:=by
  unfold rawTopNativeInsertedDescriptorMul432
  split
  · exact rawTopNativeMat2RightMulNorm432 _ (by rw [fund_norm_one])
  · exact rawTopNativeMat2LeftMulNorm432 _ (by rw [fund_norm_one])

theorem rawTopNativeInsertedDescriptorFactorExact432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n):
    rawTopNativeInsertedDescriptorFactor432 U d=
      rawTopNativeInsertedDescriptorMul432 U d∘rawTopNativeFixedColorFactor432 d.2∘rawTopNativeInsertedColorRead432 d.1:=by
  funext a
  rcases d with ⟨e,s⟩
  cases s
  · change fundamental ((actualFrameExpGroup (fun c=>a (e,c))*U e)⁻¹)=
      fundamental ((U e)⁻¹)*fundamental ((actualFrameExpGroup (fun c=>a (e,c)))⁻¹)
    rw [mul_inv_rev,fund_mul]
  · change fundamental (actualFrameExpGroup (fun c=>a (e,c))*U e)=
      fundamental (actualFrameExpGroup (fun c=>a (e,c)))*fundamental (U e)
    rw [fund_mul]

theorem rawTopNativeInsertedDescriptorSmooth432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n):
    ContDiff ℝ ⊤ (rawTopNativeInsertedDescriptorFactor432 U d):=by
  rw [rawTopNativeInsertedDescriptorFactorExact432]
  exact (rawTopNativeInsertedDescriptorMul432 U d).contDiff.comp
    ((rawTopNativeFixedColorFactorSmooth432 d.2).comp (rawTopNativeInsertedColorRead432 d.1).contDiff)

theorem rawTopNativeInsertedDescriptorUniformOrder432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(n:ℕ)[NeZero n],∀(U:Config n)(d:RawTopNativePhysicalDescriptor432 n)(a:ActualFrameInput n),
      ‖a‖≤1→∀ k : ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeInsertedDescriptorFactor432 U d) a‖≤D^k:=by
  obtain ⟨D,hD,hCap⟩:=rawTopNativeFixedColorCompactOrder432 K
  refine ⟨D,hD,?_⟩
  intro n _ U d a ha k hk
  let P:=rawTopNativeInsertedColorRead432 d.1
  let F:=rawTopNativeFixedColorFactor432 d.2
  let M:=rawTopNativeInsertedDescriptorMul432 U d
  have hP:‖P‖≤1:=rawTopNativeInsertedColorReadNorm432 d.1
  have hPa:‖P a‖≤1:=(P.le_opNorm a).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans ha)
  have hF:ContDiffAt ℝ k F (P a):=(rawTopNativeFixedColorFactorSmooth432 d.2).contDiffAt.of_le (by simp)
  have hS:ContDiffAt ℝ k (F∘P) a:=hF.comp a P.contDiff.contDiffAt
  rw [rawTopNativeInsertedDescriptorFactorExact432]
  refine (M.norm_iteratedFDeriv_comp_left hS (x:=a) (n:=k) le_rfl).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeInsertedDescriptorMulNorm432 U d)).trans
    ((rawTopNativeLocalLinearJetNormAt432 P hP F a k hF).trans (hCap d.2 k hk (P a) hPa))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeInsertedDescriptorFactorExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeInsertedDescriptorUniformOrder432
