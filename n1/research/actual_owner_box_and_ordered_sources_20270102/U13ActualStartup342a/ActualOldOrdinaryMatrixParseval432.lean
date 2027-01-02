import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Norm
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 300000
theorem actualOldOrdinaryMatrixParseval432 {I:Type*}[Fintype I][DecidableEq I]
    (U V:Matrix I I ℂ)(hVU:V*U=1)(hstar:∀l r,conj (U r l)=V l r)(F:I→ℂ):
    ∑r:I,‖(U*ᵥF) r‖^2=∑l:I,‖F l‖^2:=by
  have hV:Uᴴ=V:=by ext l r;exact hstar l r
  have he:star (U*ᵥF) ⬝ᵥ (U*ᵥF)=star F ⬝ᵥ F:=by
    rw [Matrix.star_mulVec,hV,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hVU,Matrix.one_mulVec]
  have hreal(G':I→ℂ):(star G' ⬝ᵥ G').re=∑r:I,‖G' r‖^2:=by
    unfold dotProduct
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro r _
    change (conj (G' r)*G' r).re=‖G' r‖^2
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have hr:=congrArg Complex.re he
  rw [hreal,hreal] at hr
  exact hr

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryMatrixParseval432
