import XuGap.OriginalShortPole851
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
namespace XuGap.NativeSchwartz
noncomputable section
variable (D A u d N:ℝ→ℝ) (a u' d' n':ℝ)
 (hD:HasDerivAt D 0 0) (hA:HasDerivAt A a 0)
 (hu:HasDerivAt u u' 0) (hd:HasDerivAt d d' 0) (hN:HasDerivAt N n' 0)
 (hD0:D 0=0) (hA0:A 0=1) (hd0:d 0=0) (hN0:N 0=2)
include hD hN hD0 hN0 in
/-- Original smooth reciprocal numerator D vanishes to second order at
zero; the common pole-removed denominator has value two. -/
theorem originalShortPoleScalarSlope851:
    HasDerivAt (fun t=>D t/N t) 0 0:=by
  have hh:=hD.div hN (by rw [hN0];norm_num)
  simpa [hD0,hN0] using hh
include hD hA hu hd hN hD0 hA0 hd0 hN0 in
/-- Same smooth *vector* numerator D u + A d, not an independent
renormalized slope. The original d'(0)=axis yields half that axis;
all derivatives of older history u, box A and denominator cancel. -/
theorem originalShortPoleVectorSlope851:
    HasDerivAt (fun t=>(D t*u t+A t*d t)/N t) (d'/2) 0:=by
  have hp:HasDerivAt (fun t=>D t*u t+A t*d t) d' 0:=by
    simpa [hD0,hA0,hd0] using HasDerivAt.add (hD.mul hu) (hA.mul hd)
  have hh:=hp.div hN (by rw [hN0];norm_num)
  simp only [hD0,hA0,hd0,hN0,zero_mul,one_mul,mul_zero,zero_add,sub_zero] at hh
  convert hh using 1
  ring
#print axioms originalShortPoleScalarSlope851
#print axioms originalShortPoleVectorSlope851
end
end XuGap.NativeSchwartz
