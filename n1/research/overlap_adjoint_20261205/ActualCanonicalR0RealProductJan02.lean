import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Exact k=0 real product of the original one-law R0 factors.
Only genuine nonnegative masses enter. In particular the
fourth-root ratio factor becomes one product of x, not a
second root per endpoint, and the rare factor remains once. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped ENNReal

theorem actualCanonicalR0RealProductJan02
    (D B x P R Sc:ℝ)(hD:0≤D)(hB:0≤B)(hx:0≤x)(hSc:0≤Sc):
    (ENNReal.ofReal D*(ENNReal.ofReal B*
      (ENNReal.ofReal (x^4*Real.exp P))^(1/4:ℝ)*
      (ENNReal.ofReal (Real.exp R))^(1/4:ℝ)*
      (ENNReal.ofReal (Sc^2*Real.exp (3/4)))^(1/2:ℝ))).toReal=
      D*B*x*Real.exp (P/4)*Real.exp (R/4)*Sc*Real.exp (3/8):=by
  have h4:(x^4)^((1:ℝ)/4)=x:=by
    rw [←Real.rpow_natCast_mul hx 4]
    norm_num
  have h2:(Sc^2)^((1:ℝ)/2)=Sc:=by
    rw [←Real.rpow_natCast_mul hSc 2]
    norm_num
  simp only [ENNReal.toReal_mul,←ENNReal.toReal_rpow]
  rw [ENNReal.toReal_ofReal hD,ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hx _) (Real.exp_nonneg _)),
      ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hSc _) (Real.exp_nonneg _))]
  rw [Real.mul_rpow (pow_nonneg hx _) (Real.exp_nonneg _),
      Real.mul_rpow (pow_nonneg hSc _) (Real.exp_nonneg _),h4,h2]
  rw [←Real.exp_mul,←Real.exp_mul,←Real.exp_mul]
  ring_nf

end Step17Source.Occupied.Marked
