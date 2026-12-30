import XuGap.WardImbalanceExponential

/-!
# A polynomial split of the centered mass complement
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.OriginalMeasure
namespace XuGap.WardImbalance

variable {I : Type} [Fintype I] [DecidableEq I]

variable (P R C : Matrix I I ℂ)

def leftFactor := 1 - P * R

def rightFactor := 1 - (1-P) * R

theorem close_product (hp : P*P = P) (hr : P*R = R*P) :
    rightFactor P R * leftFactor P R = 1-R := by
  have hv : (1-P) * R * (P * R) = 0 := by
    rw [← mul_assoc,mul_assoc (1-P) R,← hr,← mul_assoc,sub_mul,one_mul,hp,
      sub_self,zero_mul,zero_mul]
  rw [rightFactor,leftFactor,sub_mul,one_mul,mul_sub,hv,sub_zero,mul_one,sub_mul,one_mul]
  abel

theorem exchange (hp : Pᵀ * C = C*(1-P)) (hr : Rᵀ*C = C*R)
    (hc : P*R = R*P) :
    (leftFactor P R)ᵀ * C = C * rightFactor P R := by
  have hv : R*(1-P) = (1-P)*R := by rw [mul_sub,sub_mul,mul_one,one_mul,hc]
  rw [leftFactor,rightFactor,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,
    sub_mul,one_mul,mul_assoc,hp,← mul_assoc,hr,mul_assoc,hv,mul_sub,mul_one]

theorem exchange_back (hp : Pᵀ * C = C*(1-P)) (hr : Rᵀ*C = C*R)
    (hc : P*R = R*P) :
    (rightFactor P R)ᵀ * C = C * leftFactor P R := by
  have h : (1-P)ᵀ*C = C*(1-(1-P)) := by
    rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,hp,mul_sub,mul_one,sub_sub_cancel,sub_sub_cancel]
  have q : (1-P)*R = R*(1-P) := by rw [mul_sub,sub_mul,mul_one,one_mul,hc]
  simpa only [leftFactor,rightFactor,sub_sub_cancel] using exchange _ _ _ h hr q

#print axioms XuGap.WardImbalance.leftFactor
#print axioms XuGap.WardImbalance.rightFactor
#print axioms XuGap.WardImbalance.close_product
#print axioms XuGap.WardImbalance.exchange
#print axioms XuGap.WardImbalance.exchange_back

end XuGap.WardImbalance
