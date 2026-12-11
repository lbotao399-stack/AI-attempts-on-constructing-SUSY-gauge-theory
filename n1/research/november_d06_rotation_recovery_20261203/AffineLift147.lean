import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace D06AffineLift147

/-- Two-sided Galerkin residual identity. In the matrix instance unstarred
and starred endpoints are embedded as independent rows and columns. -/
theorem residualPair {R : Type*} [Ring R] (a f vl vr xl xr : R)
    (ha : a*f=1) (hf : f*a=1) :
    vl*f*vr = xl*vr+vl*xr-xl*a*xr+(vl-xl*a)*f*(vr-a*xr) := by
  symm
  calc
    _ = vl*f*vr + xl*vr - xl*(a*f)*vr + vl*xr-vl*(f*a)*xr
          -xl*a*xr+xl*(a*f)*a*xr := by noncomm_ring
    _ = vl*f*vr := by rw [ha,hf]; simp

/-- Cross terms when separating the two affine endpoint factors. -/
theorem completeMetric {R : Type*} [Ring R] (l r wL wR f a : R)
    (ha : a*f=1) (hf : f*a=1) :
    (wL+l*a)*f*(wR+a*r) =
       wL*f*wR+wL*r+l*wR+l*a*r := by
  calc
    _ = wL*f*wR+wL*(f*a)*r+l*(a*f)*wR+l*(a*f)*a*r := by noncomm_ring
    _ = _ := by rw [ha,hf]; simp

/-- Scalar coefficient of the constant/singular polynomial after splitting.
l and r already denote the left/right M-inverse endpoints. -/
theorem constantAndLinear {R : Type*} [Ring R] (l r uL u h zm : R) :
    (uL-l*h)*r+l*(u-h*r)+l*(h+zm)*r=
    uL*r+l*u-l*h*r+l*zm*r := by noncomm_ring

/-- The static high lift cancels the high row of H before a full clock shift. -/
theorem residualHigh {R : Type*} [Ring R] (h c d y v z : R)
    (hc : h*c=1) :
    v-(d*y+(h+z)*(c*v-c*d*y)) = -z*(c*v-c*d*y) := by
  calc
    _ = v-d*y-(h*c)*v+(h*c)*d*y-z*(c*v-c*d*y) := by noncomm_ring
    _ = _ := by rw [hc]; simp

/-- A section annihilating the lifted frame need not annihilate the spectral low row. -/
theorem orthogonalityResidual {R : Type*} [Ring R] (el b c eh : R)
    (hz : el-b*c*eh=0) : el=b*c*eh := sub_eq_zero.mp hz

/-- A finite scalar guard: frozen-metric heat pole -2 is not the
corrected pole -1 at M=2. These are different approximants. -/
theorem poleGuard : ((1:ℚ)/(2+2*3)) ≠ 1/(2+3) := by norm_num

#print axioms residualPair
#print axioms completeMetric
#print axioms constantAndLinear
#print axioms residualHigh
#print axioms orthogonalityResidual
#print axioms poleGuard
end D06AffineLift147
