import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace D06HaarForce138

/-- The opposite placement is electric-relative, not the pointwise
Cholesky commutator. Work with a finite algebra, not a naked inverse
on an arbitrary vector in the analytic model. -/
theorem electric_bridge {R : Type*} [Ring R] (k ki M : R)
    (h₁ : k*ki=1) (h₂ : ki*k=1) :
    k*(ki*M*k-k*M*ki)*k = M*(k*k)-(k*k)*M := by
  calc
    _ = (k*ki)*M*(k*k)-(k*k)*M*(ki*k) := by noncomm_ring
    _ = _ := by rw [h₁,h₂,one_mul,mul_one]

theorem j_bridge {R : Type*} [Ring R] (M Jd J K : R)
    (h₁ : M*Jd=Jd*M) (h₂ : M*J=J*M) :
    M*(Jd*K*J)-(Jd*K*J)*M = Jd*(M*K-K*M)*J := by
  calc
    _ = (M*Jd)*K*J-Jd*K*(J*M) := by noncomm_ring
    _ = (Jd*M)*K*J-Jd*K*(M*J) := by rw [h₁,h₂]
    _ = _ := by noncomm_ring

/-- Dot product is the real part of u v^-1 for unit real quaternion
coordinates (no pointwise contact is subtracted). -/
theorem quaternion_dot {R : Type*} [CommRing R] (a b c d e f g h : R) :
    a*e-b*(-f)-c*(-g)-d*(-h) = a*e+b*f+c*g+d*h := by ring

/-- Positive force sign follows from the genuine strict completeness. -/
theorem haar_strict_sign {R : Type*} [CommRing R]
    (g₀ g₁ f rim : R) (h₀ : g₀=0) (hf : g₀-g₁=4*f+rim) :
    -g₁=4*f+rim := by simpa [h₀] using hf

theorem raw_to_tangent {R : Type*} [CommRing R]
    (c G F E : R) (h : -G=4*F+E) :
    -3*c*G=12*c*F+3*c*E := by
  calc
    _ = 3*c*(-G) := by ring
    _ = _ := by rw [h]; ring

/-- Symmetric relative spread is exactly the weighted difference of the
two matched legs. -/
theorem symmetric_spread {R : Type*} [CommRing R] (q qi : R)
    (h : q*qi=1) : (1-q)^2*qi = q+qi-2 := by
  calc
    _ = qi - 2*(q*qi) + q*(q*qi) := by ring
    _ = _ := by rw [h]; ring

theorem inverse_first_moment {R : Type*} [CommRing R] (q qi : R)
    (h : q*qi=1) : qi-1 = (1-q)+(1-q)^2*qi := by
  rw [symmetric_spread q qi h]
  ring

#print axioms symmetric_spread
#print axioms inverse_first_moment
#print axioms electric_bridge
#print axioms j_bridge
#print axioms quaternion_dot
#print axioms haar_strict_sign
#print axioms raw_to_tangent
end D06HaarForce138
