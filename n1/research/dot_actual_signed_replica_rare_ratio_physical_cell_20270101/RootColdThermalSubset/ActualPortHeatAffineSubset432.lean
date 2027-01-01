import ActualPortHeatPairSubsetGaussian432
/-! Exact affine Gaussian for the finite weighted paired projections.
A base quadratic is carried through the literal subset roster, so no
inverse of the physical overlap, equal rank, or Pfaffian branch is
needed. The spectral P_j roster remains a distinct physical input. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatAffineSubset432(A:Op n)(l:List (ℂ×Op n))
    (ht:∀e∈l,1+e.1≠0)(hA:∀e∈l,actualPortGrassForm432 e.2^2=0):
    ((actualPortHeatPairSubsetWords432 l).map fun e=>e.1 •
      actualPortGrassGaussian432 (A+e.2)).sum=
      ((l.map fun e=>1+e.1).prod) •
        actualPortGrassGaussian432 (A+(l.map fun e=>(e.1/(1+e.1)) • e.2).sum):=by
  simp_rw [actualPortGrassGaussianAdd432]
  have h: ((actualPortHeatPairSubsetWords432 l).map fun e=>e.1 •
      (actualPortGrassGaussian432 A*actualPortGrassGaussian432 e.2)).sum=
      actualPortGrassGaussian432 A*
        ((actualPortHeatPairSubsetWords432 l).map fun e=>e.1 • actualPortGrassGaussian432 e.2).sum:=by
    induction actualPortHeatPairSubsetWords432 l with
    | nil=>simp
    | cons e L ih=>
      simp only [List.map_cons,List.sum_cons,mul_add]
      rw [ih,Algebra.mul_smul_comm]
  rw [h,actualPortHeatPairSubsetProduct432,actualPortHeatPairWeightedProduct432 l ht hA,
    Algebra.mul_smul_comm]
end
end Paper
#print axioms Paper.actualPortHeatAffineSubset432
