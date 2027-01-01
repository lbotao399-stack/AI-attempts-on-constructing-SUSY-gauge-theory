import ActualOldNativeActiveForestZero432
import XuGap.ActualU1AdjointAlgebraU01

/-! Literal physical local left gauge color rotation by actual
SU2 adjoint (not arbitrary orthogonal matrix). A full three-color
link norm is preserved; individual color slots need not be. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section

theorem actualOldAdjColorColumnsOrtho432(g:SU2)(b d:Fin 3):
    ∑c:Fin 3,adjColor g c b*adjColor g c d=(if b=d then 1 else 0):=by
  have h:=congrArg (fun A:Mat3=>Complex.re (A b d)) (adjoint_unitaryL g)
  by_cases hb:b=d <;> simpa [adMatrix,Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,
    Complex.ofReal_mul,Complex.re_sum,hb] using h

theorem actualOldAdjColorNorm432(g:SU2)(v:Fin 3→ℝ):
    ∑c:Fin 3,(∑b:Fin 3,adjColor g c b*v b)^2=∑b:Fin 3,(v b)^2:=by
  have h0:=actualOldAdjColorColumnsOrtho432 g 0 0
  have h1:=actualOldAdjColorColumnsOrtho432 g 1 1
  have h2:=actualOldAdjColorColumnsOrtho432 g 2 2
  have h01:=actualOldAdjColorColumnsOrtho432 g 0 1
  have h02:=actualOldAdjColorColumnsOrtho432 g 0 2
  have h12:=actualOldAdjColorColumnsOrtho432 g 1 2
  norm_num [Fin.sum_univ_three,show (0:Fin 3)≠2 by decide, show (1:Fin 3)≠2 by decide] at h0 h1 h2 h01 h02 h12 ⊢
  linear_combination (v 0)^2*h0+(v 1)^2*h1+(v 2)^2*h2+
    2*v 0*v 1*h01+2*v 0*v 2*h02+2*v 1*v 2*h12

variable {n:ℕ}[NeZero n]
def actualOldLocalGaugeRotateVector432(g:Site n→SU2)(v:Link n×Fin 3→ℝ):Link n×Fin 3→ℝ:=
  fun q=>∑b:Fin 3,adjColor (g q.1.1) q.2 b*v (q.1,b)

theorem actualOldLocalGaugeRotateLinkNorm432(g:Site n→SU2)(v:Link n×Fin 3→ℝ)(e:Link n):
    ∑c:Fin 3,(actualOldLocalGaugeRotateVector432 g v (e,c))^2=∑c:Fin 3,(v (e,c))^2:=
  actualOldAdjColorNorm432 (g e.1) (fun c=>v (e,c))

theorem actualOldLocalGaugeOriginalCoordinateBound432(g:Site n→SU2)(v:Link n×Fin 3→ℝ)(e:Link n)(c:Fin 3):
    (v (e,c))^2≤∑d:Fin 3,(actualOldLocalGaugeRotateVector432 g v (e,d))^2:=by
  rw [actualOldLocalGaugeRotateLinkNorm432]
  exact Finset.single_le_sum (f:=fun d:Fin 3=>(v (e,d))^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ c)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalGaugeRotateLinkNorm432
#print axioms Step17Source.Occupied.Marked.actualOldLocalGaugeOriginalCoordinateBound432
