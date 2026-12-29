import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace XuGap
section
variable {R:Type} [Ring R]
/-- Literal resolvent difference for the original curvature matrix and
its leading Maxwell Taylor symbol. No commutation assumption. -/
theorem actualShortCurlInverseDifference (A A0 B B0:R)
    (hA:B*A=1) (hA0:A0*B0=1):
    B-B0=B*(A0-A)*B0:=by
  rw [mul_sub,sub_mul,mul_assoc B A0 B0,hA0,hA,mul_one,one_mul]
/-- Literal three-term curl covariance difference, preserving
the same actual d1, metric diagonal and adjoint factors. -/
theorem actualShortCurlTelescoping (d d0 B B0 t t0:R):
    d*B*t-d0*B0*t0=(d-d0)*B*t+d0*(B-B0)*t+d0*B0*(t-t0):=by
  noncomm_ring
end
section
variable {R:Type} [NormedRing R]
/-- Product symbol remainder order arithmetic from actual d,d0,B,B0
norm estimates at fixed |p|=r>0. Left/right linear and difference
costs, inverse difference order −1, difference total order1. -/
theorem actualShortCurlTelescoping_norm (d d0 B B0 t t0:R) (r C:ℝ)
    (hr:0<r) (hC:0≤C)
    (hd:‖d-d0‖≤C*r^2) (ht:‖t-t0‖≤C*r^2)
    (hd0:‖d0‖≤C*r) (ht1:‖t‖≤C*r)
    (hB:‖B‖≤C/r^2) (hB0:‖B0‖≤C/r^2) (hDiff:‖B-B0‖≤C/r):
    ‖d*B*t-d0*B0*t0‖≤3*C^3*r:=by
  rw [actualShortCurlTelescoping]
  have h1:‖(d-d0)*B*t‖≤C^3*r:=by
    calc
      _≤‖(d-d0)*B‖*‖t‖:=norm_mul_le _ _
      _≤(‖d-d0‖*‖B‖)*‖t‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _≤((C*r^2)*(C/r^2))*(C*r):=
        mul_le_mul (mul_le_mul hd hB (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))) ht1 (norm_nonneg _) (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (div_nonneg hC (sq_nonneg _)))
      _=C^3*r:=by field_simp;ring
  have h2:‖d0*(B-B0)*t‖≤C^3*r:=by
    calc
      _≤‖d0*(B-B0)‖*‖t‖:=norm_mul_le _ _
      _≤(‖d0‖*‖B-B0‖)*‖t‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _≤((C*r)*(C/r))*(C*r):=
        mul_le_mul (mul_le_mul hd0 hDiff (norm_nonneg _) (mul_nonneg hC hr.le)) ht1 (norm_nonneg _) (mul_nonneg (mul_nonneg hC hr.le) (div_nonneg hC hr.le))
      _=C^3*r:=by field_simp;ring
  have h3:‖d0*B0*(t-t0)‖≤C^3*r:=by
    calc
      _≤‖d0*B0‖*‖t-t0‖:=norm_mul_le _ _
      _≤(‖d0‖*‖B0‖)*‖t-t0‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _≤((C*r)*(C/r^2))*(C*r^2):=
        mul_le_mul (mul_le_mul hd0 hB0 (norm_nonneg _) (mul_nonneg hC hr.le)) ht (norm_nonneg _) (mul_nonneg (mul_nonneg hC hr.le) (div_nonneg hC (sq_nonneg _)))
      _=C^3*r:=by field_simp;ring
  have h:‖(d-d0)*B*t+d0*(B-B0)*t+d0*B0*(t-t0)‖≤
      ‖(d-d0)*B*t‖+‖d0*(B-B0)*t‖+‖d0*B0*(t-t0)‖:=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  linarith
#print axioms actualShortCurlInverseDifference
#print axioms actualShortCurlTelescoping
#print axioms actualShortCurlTelescoping_norm
end
end XuGap
