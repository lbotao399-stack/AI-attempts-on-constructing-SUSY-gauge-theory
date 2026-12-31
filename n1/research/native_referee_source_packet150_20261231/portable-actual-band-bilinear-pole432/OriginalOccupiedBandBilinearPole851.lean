import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.LinearCombination

/-! Literal original occupied Bands (2)--(5), using bilinear
analytic dot, NOT Hermitian norm at complex momentum. Prove
divisible polynomial before any inversion at D=0. -/
namespace XuGap.OriginalOccupiedBandBilinearPole851
open scoped BigOperators
variable {K:Type*}[Field K]

def dot (u v:Fin 4→K):K:=∑i,u i*v i
def denominator (D A W:K)(u d:Fin 4→K):K:=
  D*(1+dot u u)+2*A*dot d u+A^2*W
def numerator (D A:K)(u d:Fin 4→K):Fin 4→K:=fun i=>D*u i+A*d i

theorem originalBandPolynomial (D A W:K)(u d:Fin 4→K)
    (hd:dot d d=D*W):
    D^2+dot (numerator D A u d) (numerator D A u d)=
      D*denominator D A W u d:=by
  unfold denominator numerator dot at *
  simp only
  have he:∀i:Fin 4,(D*u i+A*d i)*(D*u i+A*d i)=
      D^2*(u i*u i)+2*D*A*(d i*u i)+A^2*(d i*d i):=by
    intro i
    ring1
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hd]
  ring1

theorem originalBandVectorPunctured (D A:K)(u d:Fin 4→K)
    (hD:D≠0)(i:Fin 4):
    u i+A*d i/D=numerator D A u d i/D:=by
  unfold numerator
  field_simp

theorem originalBandDotPunctured (D A W:K)(u d:Fin 4→K)
    (hd:dot d d=D*W)(hD:D≠0):
    1+dot (fun i=>u i+A*d i/D) (fun i=>u i+A*d i/D)=
      denominator D A W u d/D:=by
  simp_rw [originalBandVectorPunctured D A u d hD]
  unfold dot
  simp_rw [div_mul_div_comm]
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  have hp:=originalBandPolynomial D A W u d hd
  unfold dot at hp
  simp_rw [←pow_two] at hp
  field_simp
  linear_combination hp

theorem originalBandReciprocal (D A W:K)(u d:Fin 4→K)
    (hd:dot d d=D*W)(hD:D≠0)(hH:denominator D A W u d≠0):
    (1+dot (fun i=>u i+A*d i/D) (fun i=>u i+A*d i/D))⁻¹=
      D/denominator D A W u d:=by
  rw [originalBandDotPunctured D A W u d hd hD]
  field_simp

theorem originalBandRegularVector (D A W:K)(u d:Fin 4→K)
    (hd:dot d d=D*W)(hD:D≠0)(hH:denominator D A W u d≠0)(i:Fin 4):
    (u i+A*d i/D)/
      (1+dot (fun i=>u i+A*d i/D) (fun i=>u i+A*d i/D))=
      numerator D A u d i/denominator D A W u d:=by
  rw [originalBandDotPunctured D A W u d hd hD,originalBandVectorPunctured D A u d hD]
  field_simp

theorem originalBandAtOrigin (A:K)(u:Fin 4→K):
    denominator 0 A 2 u (fun _=>0)=2*A^2 ∧
      numerator 0 A u (fun _=>0)=(fun _=>0):=by
  constructor
  · unfold denominator dot
    simp
    ring1
  · funext i
    simp [numerator]

/-- Exact polynomial Clifford coefficient norm, before dividing by H.
It holds on the full D=0 set, including nonzero bilinear null d. -/
theorem originalBandCliffordPolynomial (D A W:K)(u d:Fin 4→K)
    (hd:dot d d=D*W):
    (2*D-denominator D A W u d)^2+
      4*dot (numerator D A u d) (numerator D A u d)=
        (denominator D A W u d)^2:=by
  have hp:=originalBandPolynomial D A W u d hd
  linear_combination 4*hp

end XuGap.OriginalOccupiedBandBilinearPole851
#print axioms XuGap.OriginalOccupiedBandBilinearPole851.originalBandPolynomial
#print axioms XuGap.OriginalOccupiedBandBilinearPole851.originalBandVectorPunctured
#print axioms XuGap.OriginalOccupiedBandBilinearPole851.originalBandDotPunctured
#print axioms XuGap.OriginalOccupiedBandBilinearPole851.originalBandReciprocal
#print axioms XuGap.OriginalOccupiedBandBilinearPole851.originalBandRegularVector
#print axioms XuGap.OriginalOccupiedBandBilinearPole851.originalBandAtOrigin

#print axioms XuGap.OriginalOccupiedBandBilinearPole851.originalBandCliffordPolynomial
