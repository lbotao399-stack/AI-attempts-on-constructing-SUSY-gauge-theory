import Step05ActualNativePhysicalCovFaceDiagonal432
import Step05ActualNativePhysicalDiagonalPolynomialReceiver432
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

theorem rawTopNativeActualCovFaceAllBasisPolynomial432(A:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3)
    (k:ℕ)(hk:k≤4):
    rawTopPhysicalCovFaceCoeff432 A x p i j k c=
      ∑q:Fin k→S,rawTopNativePhysicalPolarized432
        (fun B:V=>rawTopPhysicalCovFaceCoeff432 B x p i j k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))*∏t:Fin k,A (q t).1 (q t).2:=by
  classical
  let f:=rawTopNativePhysicalCovLeaf432 x p i j c
  let M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ:=(k.factorial:ℝ)⁻¹ • (iteratedFDeriv ℝ k f 0).toMultilinearMap
  have hM(B:V):M (fun _=>B)=rawTopPhysicalCovFaceCoeff432 B x p i j k c:=by
    change (k.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun _=>B)=_
    rw [←div_eq_inv_mul]
    exact rawTopNativeActualCovFaceDiagonal432 B x p i j c k hk
  have h:=rawTopNativeDiagonalPolynomialReceiver432 M
    (fun B:V=>rawTopPhysicalCovFaceCoeff432 B x p i j k c) hM
    rawTopNativePhysicalJetBasis432 (fun q:S=>A q.1 q.2) A
    (rawTopNativePhysicalBasisExpansion432 A).symm
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCovFaceAllBasisPolynomial432
