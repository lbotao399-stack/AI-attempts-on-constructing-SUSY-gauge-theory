import ActualPortQuaternionicBasis432
import ActualPortQuaternionicEigenPair432
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
/-! Exact rebind of the original generic quaternionic induction to
real eigenspaces of the actual matrix representation. This is not
an arbitrary quaternionic basis of the entire H space: each pair
belongs to one fixed eigenvalue. -/
namespace Paper
open YM YM.CF Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][DecidableEq n]

abbrev ActualPortPairEuc432 (n:Type*):=EuclideanSpace ℂ n
def actualPortPairEucConj432 (x:ActualPortPairEuc432 n):ActualPortPairEuc432 n:=
  (WithLp.equiv 2 (n→ℂ)).symm (fun i=>star (x i))
def actualPortPairEucAnti432(J:Op n)(x:ActualPortPairEuc432 n):ActualPortPairEuc432 n:=
  Matrix.toEuclideanLin J (actualPortPairEucConj432 x)

theorem actualPortPairEucConjAt432(x:ActualPortPairEuc432 n)(i:n):
    actualPortPairEucConj432 x i=star (x i):=rfl

theorem actualPortPairEucAntiAt432(J:Op n)(x:ActualPortPairEuc432 n)(i:n):
    actualPortPairEucAnti432 J x i=
      actualPortPairConjVector432 J (fun j=>x j) i:=rfl

theorem actualPortPairEucAntiSquare432(J:Op n)(hr:cc J=J)(hJ:J*J= -1)
    (x:ActualPortPairEuc432 n):
    actualPortPairEucAnti432 J (actualPortPairEucAnti432 J x)= -x:=by
  ext i
  simp only [actualPortPairEucAntiAt432,PiLp.neg_apply]
  exact congrFun (actualPortPairConjSquare432 J hr hJ (fun j=>x j)) i

theorem actualPortPairEucAntiNeg432(J:Op n)(x:ActualPortPairEuc432 n):
    actualPortPairEucAnti432 J (-x)= -actualPortPairEucAnti432 J x:=by
  ext i
  simp only [actualPortPairEucAntiAt432,PiLp.neg_apply,actualPortPairConjVector432,star_neg]
  change (J *ᵥ -(fun i=>star (x i))) i = _
  rw [mulVec_neg]
  rfl

theorem actualPortPairEucConjInner432(x y:ActualPortPairEuc432 n):
    ⟪actualPortPairEucConj432 x,actualPortPairEucConj432 y⟫_ℂ=star ⟪x,y⟫_ℂ:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_sum,star_mul,star_star,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  change actualPortPairEucConj432 y i*star (actualPortPairEucConj432 x i)=x i*star (y i)
  rw [actualPortPairEucConjAt432,actualPortPairEucConjAt432,star_star,mul_comm]

theorem actualPortPairEucAntiInner432(J:Op n)(hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)
    (x y:ActualPortPairEuc432 n):
    ⟪actualPortPairEucAnti432 J x,actualPortPairEucAnti432 J y⟫_ℂ=star ⟪x,y⟫_ℂ:=by
  have hstar:star J= -J:=by
    have h:=congrArg Matrix.transpose hr
    simpa [cc,hsk] using h
  have hu:star J*J=1:=by rw [hstar,neg_mul,hJ,neg_neg]
  unfold actualPortPairEucAnti432
  rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hh:Matrix.toEuclideanLin J.conjTranspose
      (Matrix.toEuclideanLin J (actualPortPairEucConj432 y))=actualPortPairEucConj432 y:=by
    ext i
    simp only [Matrix.toEuclideanLin_apply]
    change ((star J) *ᵥ (J *ᵥ fun j=>actualPortPairEucConj432 y j)) i=_
    rw [Matrix.mulVec_mulVec,hu,Matrix.one_mulVec]
  rw [hh,actualPortPairEucConjInner432]

theorem actualPortQuaternionicEigenspaceBasis432(H J:Op n)(hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)
    (hHJ:H*J=J*cc H)(lam:ℝ):
    ∃L:List (ActualPortPairEuc432 n×ActualPortPairEuc432 n),
      XuGap.ActualU2QuaternionicBasis.GoodPairs (actualPortPairEucAnti432 J)
        (Module.End.eigenspace (Matrix.toEuclideanLin H) (lam:ℂ)) L:=by
  apply XuGap.ActualU2QuaternionicBasis.quaternionic_basis_exists
    (actualPortPairEucAnti432 J) (actualPortPairEucAntiSquare432 J hr hJ)
      (actualPortPairEucAntiNeg432 J) (actualPortPairEucAntiInner432 J hr hsk hJ)
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have hx':H *ᵥ (fun i=>x i)=(lam:ℂ) • (fun i=>x i):=by
    funext i
    exact congrArg (fun z:ActualPortPairEuc432 n=>z i) hx
  have hp:=actualPortPairEigenTwist432 H J hHJ lam (fun i=>x i) hx'
  ext i
  exact congrFun hp i

end
end Paper
#print axioms Paper.actualPortPairEucAntiSquare432
#print axioms Paper.actualPortPairEucAntiInner432
#print axioms Paper.actualPortQuaternionicEigenspaceBasis432
