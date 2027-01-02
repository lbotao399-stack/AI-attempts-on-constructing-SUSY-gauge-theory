import Step05ActualNativePhysicalQuadraticPolynomial432
import Step05ActualNativePhysicalCovDerivativeFour432
import Step05ActualNativePriorCovFaceRadial432
import Step05ActualNativeFiniteOrderLineCoefficient432

/-! The actual transported curvature Taylor coefficients through four
are genuinely homogeneous multilinear diagonals, and their exact
numbered polarization reconstructs the actual finite stored field. -/
set_option maxHeartbeats 750000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]
local notation "V"=>RawTopPhysicalPotential432 n
local notation "S"=>RawTopNativePhysicalJetSlot432 n

theorem rawTopNativeActualCovFaceDiagonal432(A:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3)
    (k:ℕ)(hk:k≤4):
    (iteratedFDeriv ℝ k (rawTopNativePhysicalCovLeaf432 x p i j c) 0 (fun _=>A))/(k.factorial:ℝ)=
      rawTopPhysicalCovFaceCoeff432 A x p i j k c:=by
  obtain ⟨D,hD,hB⟩:=rawTopNativePhysicalDescriptorDerivativeBoundFour432 (n:=n)
  let f:=rawTopNativePhysicalCovLeaf432 x p i j c
  have hf:ContDiffAt ℝ k f 0:=((rawTopNativePhysicalCovLeafDerivativeFour432 D hD hB x p i j c).1.of_le
    (by exact_mod_cast hk)).contDiffAt
  have hline:(fun s:ℝ=>f (s•A))=(fun s:ℝ=>rawTopRealCovFaceValue432 A s x p i j c):=by
    funext s
    rw [rawTopNativePhysicalRealCovLeafRead432]
    have hU:rawTopPhysicalRealFrame432 (s•A) 1=rawTopPhysicalRealFrame432 A s:=by
      funext e
      simp [rawTopPhysicalRealFrame432,Pi.smul_apply,smul_eq_mul]
    unfold f rawTopNativePhysicalCovLeaf432
    rw [hU]
  rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 f A k hf,hline,←rawTopNormalizedTaylorEq432]
  let B:ℝ:=∑e:Link n,‖rawTopPhysicalStoredMatrix432 A e‖
  have hB0:0≤B:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hBA:∀e,‖rawTopPhysicalStoredMatrix432 A e‖≤B:=fun e=>
    Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ e)
  exact rawTopActualCovFaceDerivative432 A x p i j c B hB0 hBA k

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCovFaceDiagonal432
