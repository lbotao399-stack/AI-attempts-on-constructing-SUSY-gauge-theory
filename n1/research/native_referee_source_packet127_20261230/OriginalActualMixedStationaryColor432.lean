import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
/-! Actual original Mixed(4)-(5): in the flat geometric tag chart
the color covariance is diagonal. A contracted cubic gradient is an
adjoint vector; two explicit pi rotations kill every color component.
The same inverse of the affine precision then makes the shift exactly
the original stationary second-order response, not an independently
chosen center. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedStationaryColor432
variable {G:Type*}[Fintype G]

def halfTurn (a c:Fin 3):ℝ:=if a=c then 1 else -1

theorem halfTurn_square (a c:Fin 3):halfTurn a c*halfTurn a c=1:=by
  by_cases h:a=c <;> simp [halfTurn,h]

def colorTraceGrad (T:G→G→G→Fin 3→Fin 3→Fin 3→ℝ)(C:Matrix G G ℝ)(i:G)(c:Fin 3):ℝ:=
  ∑ j:G,∑ k:G,∑ b:Fin 3,T i j k c b b*C j k

theorem actual_colorTraceGrad_zero
    (T:G→G→G→Fin 3→Fin 3→Fin 3→ℝ)(C:Matrix G G ℝ)
    (hT:∀ a i j k c b d,T i j k c b d=
      halfTurn a c*halfTurn a b*halfTurn a d*T i j k c b d)(i:G)(c:Fin 3):
    colorTraceGrad T C i c=0:=by
  obtain ⟨a,ha⟩:∃ a:Fin 3,a≠c:=by fin_cases c <;> decide
  have hsg:∀j k b,T i j k c b b = -T i j k c b b:=by
    intro j k b
    calc
      _=halfTurn a c*halfTurn a b*halfTurn a b*T i j k c b b:=hT a i j k c b b
      _=halfTurn a c*(halfTurn a b*halfTurn a b)*T i j k c b b:=by ring
      _=_:=by rw [halfTurn_square];simp [halfTurn,ha]
  unfold colorTraceGrad
  have hzero (j k:G)(b:Fin 3):T i j k c b b*C j k=0:=by
    have hz:T i j k c b b=0:=by linarith [hsg j k b]
    rw [hz,zero_mul]
  simp_rw [hzero]
  simp

variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_stationary_shift (A C:Matrix I I ℝ)(ν gradR gradS gradAff:I→ℝ)
    (hCA:C*A=1)(hAff:gradAff= -(A*ᵥν))(hSum:gradR=gradS-gradAff):
    ν-C*ᵥgradR= -(C*ᵥgradS):=by
  rw [hSum,hAff,Matrix.mulVec_sub,Matrix.mulVec_neg,Matrix.mulVec_mulVec,hCA,Matrix.one_mulVec]
  abel

/-- The two actual root terms combine to the same stationary response
in any real coefficient row; each even exterior coefficient can be
handled in this identity before summing the physical roots. -/
theorem actual_stationary_linear_correction (A C:Matrix I I ℝ)(ν gradR gradS gradAff L:I→ℝ)
    (hCA:C*A=1)(hAff:gradAff= -(A*ᵥν))(hSum:gradR=gradS-gradAff):
    (∑i:I,L i*ν i)-(∑i:I,L i*(C*ᵥgradR) i)=
      ∑i:I,L i*(-(C*ᵥgradS)) i:=by
  have h:=actual_stationary_shift A C ν gradR gradS gradAff hCA hAff hSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_sub]
  exact congrArg (fun q:I→ℝ=>L i*q i) h

end XuGap.OriginalActualMixedStationaryColor432
#print axioms XuGap.OriginalActualMixedStationaryColor432.halfTurn_square
#print axioms XuGap.OriginalActualMixedStationaryColor432.actual_colorTraceGrad_zero
#print axioms XuGap.OriginalActualMixedStationaryColor432.actual_stationary_shift
#print axioms XuGap.OriginalActualMixedStationaryColor432.actual_stationary_linear_correction
