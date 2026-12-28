import Mathlib
namespace XuGap.ActualNativeOccupiedUniform
noncomputable section

/-- Uniform scalar bounds in the actual positive band and stationary
graph estimates.  q is the native sign row defect; g is the bound on
the literal stationary row register. -/
theorem occupied_uniform_scalar (h q m g Q G:ℝ)
    (hq0:0 ≤ q) (hq2:q ≤ 1/2) (hm:0 ≤ m) (hg:0 ≤ g)
    (hq: q ≤ Q*h^2) (hgs:g ≤ G*h^2)
    (hb:((1+(1+12*m*(1+q/(1-q)))/2)*g*((1+12*m*(1+q/(1-q)))/2)) ≤ 1/2):
    let a:=(1+12*m*(1+q/(1-q)))/2
    let b:=(1+a)*g*a
    let d:=2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
    let e:=6*m*(q/(1-q))
    let A:=(1+24*m)/2
    let B:=(1+A)*A*G
    0 ≤ d+e ∧ d+e ≤ (12*m*Q+(3+(4/3)*(A+1/2)^2)*B)*h^2:=by
  let a:=(1+12*m*(1+q/(1-q)))/2
  let b:=(1+a)*g*a
  let d:=2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
  let e:=6*m*(q/(1-q))
  let A:=(1+24*m)/2
  let B:=(1+A)*A*G
  have hqd:0<1-q:=by linarith
  have hqr:0 ≤ q/(1-q):=by positivity
  have hqle:q/(1-q) ≤ 2*q:=by
    apply (div_le_iff₀ hqd).2
    nlinarith [mul_nonneg hq0 (show 0 ≤ 1-2*q by linarith)]
  have ha:0 ≤ a:=by dsimp [a]; positivity
  have hA:0 ≤ A:=by dsimp [A]; positivity
  have haA:a ≤ A:=by
    have hr:q/(1-q) ≤ 1:=hqle.trans (by linarith)
    dsimp [a,A]
    nlinarith [mul_le_mul_of_nonneg_left hr hm]
  have hb0:0 ≤ b:=by dsimp [b]; positivity
  have hb2:b ≤ 1/2:=hb
  have hbB:b ≤ B*h^2:=by
    dsimp [b,B]
    calc
      (1+a)*g*a ≤ (1+A)*g*A:=by
        apply mul_le_mul _ haA ha (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hg
      _ ≤ (1+A)*(G*h^2)*A:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs (by positivity)) hA
      _=(1+A)*A*G*h^2:=by ring
  have hbd:0<1-b*b:=by nlinarith [mul_nonneg hb0 (show 0 ≤ 1/2-b by linarith)]
  have hbr:0 ≤ b*b/(1-b*b):=by positivity
  have hb_sq:b*b ≤ b:=by nlinarith [mul_nonneg hb0 (show 0 ≤ 1-b by linarith)]
  have hb_den:(3/4:ℝ) ≤ 1-b*b:=by
    nlinarith [mul_nonneg hb0 (show 0 ≤ 1/2-b by linarith)]
  have hbrle:b*b/(1-b*b) ≤ (4/3)*b:=by
    calc
      _ ≤ (b*b)/(3/4):=div_le_div_of_nonneg_left (by positivity) (by norm_num) hb_den
      _ ≤ (4/3)*b:=by linarith
  have hsum:0 ≤ a+b:=by positivity
  have hsum':a+b ≤ A+1/2:=by linarith
  have hproduct:(a+b)*(b*b/(1-b*b))*(a+b) ≤ (4/3)*(A+1/2)^2*b:=by
    calc
      _ ≤ (A+1/2)*((4/3)*b)*(A+1/2):=by
        apply mul_le_mul _ hsum' hsum (by positivity)
        exact mul_le_mul hsum' hbrle hbr (by positivity)
      _=_:=by ring
  have hD:0 ≤ d:=by dsimp [d]; positivity
  have hE:0 ≤ e:=by dsimp [e]; positivity
  have hd:d ≤ (3+(4/3)*(A+1/2)^2)*b:=by dsimp [d];linarith
  have he:e ≤ 12*m*Q*h^2:=by
    dsimp [e]
    calc
      _ ≤ 6*m*(2*q):=mul_le_mul_of_nonneg_left hqle (by positivity)
      _ ≤ 6*m*(2*(Q*h^2)):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _=_:=by ring
  constructor
  · exact add_nonneg hD hE
  · change d+e ≤ (12*m*Q+(3+(4/3)*(A+1/2)^2)*B)*h^2
    calc
      _ ≤ (3+(4/3)*(A+1/2)^2)*(B*h^2)+12*m*Q*h^2:=
        add_le_add (hd.trans (mul_le_mul_of_nonneg_left hbB (by positivity))) he
      _=_:=by ring

end
end XuGap.ActualNativeOccupiedUniform
#print axioms XuGap.ActualNativeOccupiedUniform.occupied_uniform_scalar
