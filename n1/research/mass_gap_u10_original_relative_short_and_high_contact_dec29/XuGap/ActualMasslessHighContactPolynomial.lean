import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.NoncommRing
namespace XuGap
noncomputable section
open Matrix
variable {n:Type} [Fintype n] [DecidableEq n]
/-- Actual original centered inverse on the positive complement, zero on
the compulsory kernel. The high equation contact needs no inverse. -/
theorem actualMasslessSquaredContact (D X K E:Matrix n n ℂ)
    (hX:X=D.conjTranspose*D) (hDK:D*K=1-D-E)
    (hDE:D.conjTranspose*E=0):X*K=D.conjTranspose-X:=by
  calc
    X*K=D.conjTranspose*(D*K):=by rw [hX,Matrix.mul_assoc]
    _=D.conjTranspose-X:=by rw [hDK,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,←hX,hDE,sub_zero]
/-- GW relation makes the squared positive covariance another exact
contact. The explicit compulsory kernel is retained. -/
theorem actualMasslessInverseGramContact (D X K E:Matrix n n ℂ)
    (hGK:X*K=D.conjTranspose-X) (hVK:X*K.conjTranspose=D-X)
    (hDJ:D.conjTranspose*K.conjTranspose=1-D.conjTranspose-E)
    (hGW:D+D.conjTranspose=X+X):
    X*K*K.conjTranspose=1-X-E:=by
  calc
    _=(D.conjTranspose-X)*K.conjTranspose:=by rw [hGK]
    _=(1-D.conjTranspose-E)-(D-X):=by rw [sub_mul,hDJ,hVK]
    _=1-(D+D.conjTranspose)+X-E:=by noncomm_ring
    _=1-X-E:=by rw [hGW];noncomm_ring
/-- For the literal filter, the binomial complement vanishes to order
at least two in X. Thus dividing the high-complement polynomial by X
creates NO inverse and still kills the exact kernel E. -/
theorem actualMasslessFilterFourthFactor {R:Type} [Ring R]
    (G X A E:R) (r:ℕ) (hfac:1-G=A*X^(r+2)) (hXE:X*E=0):
    let P:=(1+G+G^2+G^3)*A*X^(r+1)
    1-G^4=P*X ∧ P*E=0:=by
  change 1-G^4=(1+G+G^2+G^3)*A*X^(r+1)*X ∧ (1+G+G^2+G^3)*A*X^(r+1)*E=0
  constructor
  · calc
     1-G^4=(1+G+G^2+G^3)*(1-G):=by noncomm_ring
     _=(1+G+G^2+G^3)*A*X^(r+1)*X:=by rw [hfac,pow_succ X (r+1)];noncomm_ring
  · simp [pow_succ X r,mul_assoc,hXE]
/-- High centered and high inverse-Gram contractions are finite actual
polynomial contacts when the quotient polynomial kills the kernel.
No inverse at zero, no determinant division, all rank retained. -/
theorem actualMasslessHighContactPolynomial (D X K E G P:Matrix n n ℂ)
    (hfac:1-G=P*X) (hGK:X*K=D.conjTranspose-X)
    (hGram:X*K*K.conjTranspose=1-X-E) (hPE:P*E=0):
    (1-G)*K=P*(D.conjTranspose-X) ∧
    (1-G)*K*K.conjTranspose=P*(1-X):=by
  constructor
  · rw [hfac,Matrix.mul_assoc,hGK]
  · calc
      _=P*(X*K*K.conjTranspose):=by rw [hfac];noncomm_ring
      _=P*(1-X):=by rw [hGram,Matrix.mul_sub,hPE,sub_zero]
#print axioms actualMasslessSquaredContact
#print axioms actualMasslessInverseGramContact
#print axioms actualMasslessFilterFourthFactor
#print axioms actualMasslessHighContactPolynomial
end
end XuGap
