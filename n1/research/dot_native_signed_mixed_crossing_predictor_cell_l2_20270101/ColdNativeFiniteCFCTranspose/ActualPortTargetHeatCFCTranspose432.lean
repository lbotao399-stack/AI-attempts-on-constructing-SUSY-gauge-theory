import YM.CF.Fock.Glacier
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
/-! Exact finite real polynomial interpolation of a Hermitian
matrix CFC (cf. original Paper.Pfaffian:68–101), including transpose
intertwiner. Works for tanh and sign alike, with no physical overlap
inverse or gap condition. -/
namespace Paper
open YM YM.CF Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 550000
variable {n:Type*}[Fintype n][DecidableEq n][Nonempty n]

theorem actualPortTransposeAeval432(D:Op n)(p:Polynomial ℝ):
    (Polynomial.aeval D p)ᵀ=Polynomial.aeval Dᵀ p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp [hp,hq]
  | monomial k a=>simp [Polynomial.aeval_monomial,Matrix.transpose_mul,Matrix.transpose_pow,Algebra.algebraMap_eq_smul_one]

theorem actualPortIntertwineAeval432 {C D E:Op n}(h:E*C=C*D)(p:Polynomial ℝ):
    Polynomial.aeval E p*C=C*Polynomial.aeval D p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp [hp,hq,add_mul,mul_add]
  | monomial k a=>
    have hh:E^k*C=C*D^k:=by
      induction k with
      | zero=>simp
      | succ k ih=>rw [pow_succ,mul_assoc,h,←mul_assoc,ih,mul_assoc,←pow_succ]
    simp [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,hh]

theorem actualPortCFCPolynomial432(A:Op n)(h:IsSelfAdjoint A)(f:ℝ→ℝ):
    ∃p:Polynomial ℝ,cfc f A=Polynomial.aeval A p:=by
  classical
  let fin:=A.finite_real_spectrum
  refine ⟨Lagrange.interpolate fin.toFinset id f,?_⟩
  rw [←cfc_polynomial _ A h]
  exact cfc_congr fun z hz=>(Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (fin.mem_toFinset.mpr hz)).symm

theorem actualPortTargetCFCTransposeIntertwine432(H J:Op n)(hh:IsSelfAdjoint H)
    (h:Hᵀ*J=J*H)(f:ℝ→ℝ):
    (cfc f H)ᵀ*J=J*cfc f H:=by
  obtain ⟨p,hp⟩:=actualPortCFCPolynomial432 H hh f
  rw [hp,actualPortTransposeAeval432]
  exact actualPortIntertwineAeval432 h p
end
end Paper
#print axioms Paper.actualPortTransposeAeval432
#print axioms Paper.actualPortIntertwineAeval432
#print axioms Paper.actualPortCFCPolynomial432
#print axioms Paper.actualPortTargetCFCTransposeIntertwine432
