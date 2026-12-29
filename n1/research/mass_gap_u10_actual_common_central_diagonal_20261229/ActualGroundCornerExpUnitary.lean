import XuGap.ActualCommonGraphExactAbelian
import Mathlib.Analysis.CStarAlgebra.Exponential
noncomputable section
open NormedSpace
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

def actualGroundExp (A:H→L[ℂ]H) (t:ℝ):H→L[ℂ]H:=
  exp ℝ (t•(Complex.I•A))

theorem actualGroundExp_unitary (A:H→L[ℂ]H) (hA:IsSelfAdjoint A) (t:ℝ):
    actualGroundExp A t∈unitary (H→L[ℂ]H):=by
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  rw [star_smul,star_trivial,star_smul,show star Complex.I = -Complex.I from Complex.conj_I,hA.star_eq,neg_smul,smul_neg]

theorem actualGroundExp_commute (A C:H→L[ℂ]H) (h:Commute A C) (t:ℝ):
    Commute (actualGroundExp A t) C:=
  ((h.smul_left Complex.I).smul_left t).exp_left ℝ

#print axioms XuGap.actualGroundExp_unitary
#print axioms XuGap.actualGroundExp_commute
end XuGap
