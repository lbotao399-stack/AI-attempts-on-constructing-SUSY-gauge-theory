import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace WardFermionCut132

-- Full endpoint test, with no commutation of B's or phi's.
theorem profile_cross_split {A : Type*} [Ring A] (Bu Bv pu pv : A) :
    pu*(Bv-Bu)+(Bv-Bu)*pv =
      (pu+pv)*Bv-Bu*(pu+pv)+(Bu*pu-pu*Bu)+(Bv*pv-pv*Bv) := by
  noncomm_ring

-- The inverse cancellations are on their own respective time slices.
theorem separated_inverse_cancel {A : Type*} [Ring A]
    (Bu Bv U V pu pv : A) (hu : U*Bu=1) (hv : Bv*V=1) :
    U*(pu*(Bv-Bu)+(Bv-Bu)*pv)*V =
      U*(pu+pv)-(pu+pv)*V +
        U*((Bu*pu-pu*Bu)+(Bv*pv-pv*Bv))*V := by
  rw [profile_cross_split]
  calc
    _ = (U*(pu+pv))*(Bv*V)-(U*Bu)*((pu+pv)*V)
        + U*((Bu*pu-pu*Bu)+(Bv*pv-pv*Bv))*V := by noncomm_ring
    _ = _ := by rw [hu,hv,mul_one,one_mul]

-- Literal one-link commutator with deterministic site profile:
-- g = phi(x+i)-phi(x) in the stored outgoing-link anchor convention.
theorem forward_backward_gradient {A : Type*} [Ring A]
    (T Ts phi g : A)
    (hf : T*phi-phi*T=g*T)
    (hb : Ts*phi-phi*Ts=-(Ts*g)) :
    (T+Ts)*phi-phi*(T+Ts)=g*T-Ts*g := by
  calc
    _ = (T*phi-phi*T)+(Ts*phi-phi*Ts) := by noncomm_ring
    _ = _ := by rw [hf,hb]; noncomm_ring

-- Future plus past electric orientations both accompany the negative
-- undivided spatial action derivative.
theorem chronological_A {A : Type*} [Ring A] (D W : A) :
    -(W*D) + (-(D*W)) = -(D*W+W*D) := by abel

-- Joint same-center contact on distinct links, not the product of
-- single-mark relative sources.
theorem joint_A {A : Type*} [Ring A] (Dx Dy W : A)
    (hc : Dx*Dy=Dy*Dx) :
    Dx*Dy*W + Dy*W*Dx + Dx*W*Dy + W*Dx*Dy =
      Dx*(Dy*W+W*Dy)+(Dy*W+W*Dy)*Dx := by
  have hw : W*Dx*Dy = W*Dy*Dx := by
    rw [mul_assoc W Dx Dy,hc,← mul_assoc W Dy Dx]
  rw [hw]
  noncomm_ring

-- The retained gradient has the exact square multiplier. If t is the
-- old N^{-gamma}, the new residual costs at most the soft volume W^3.
theorem external_gradient_pays_cube (W t : ℝ)
    (hW : 0≤W) (hW1 : W≤1) (_ht : 0≤t) (ht1 : t≤1) :
    W^2*(W^3+W*t) ≤ 2*W^3 := by
  have hw2 : W^2 ≤ 1 := by nlinarith [mul_nonneg hW (sub_nonneg.mpr hW1)]
  have hwt : W^2+t ≤ 2 := by linarith
  calc
    _ = W^3*(W^2+t) := by ring
    _ ≤ W^3*2 := mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = _ := by ring

#print axioms profile_cross_split
#print axioms separated_inverse_cancel
#print axioms forward_backward_gradient
#print axioms chronological_A
#print axioms joint_A
#print axioms external_gradient_pays_cube

end WardFermionCut132
