import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
namespace CurvedCommonWardC0Matching

/-- The two true stationary linear equations cancel the vertical
quadratic gradient; scalar p commutes with the matrix products. -/
theorem flat_gradient {R : Type*} [Ring R] (H U Pt P K q p : R)
    (h1:H*U=Pt*K) (h2:1-P*U=q*K) (hqp:p*q=1)
    (hcomm:p*Pt=Pt*p) :
    H*U-p*Pt*(1-P*U)=0 := by
  rw [h1,h2,hcomm,mul_assoc Pt p (q*K),← mul_assoc p q K,hqp,one_mul,sub_self]

/-- Mean difference from an exact averaged Hessian equation. -/
theorem critical_mean {R : Type*} [Ring R] (K J a μ r : R)
    (h:J*K=1) (h0:K*(a-μ)= -r) : a-μ= -(J*r) := by
  have he:=congrArg (fun z=>J*z) h0
  rw [←mul_assoc,h,one_mul,mul_neg] at he
  exact he

/-- Exact true-Hessian covariance difference with the OLD actual
shreds A*C−I, in its required order. -/
theorem padded_resolvent {R : Type*} [Ring R] (K J A C S : R)
    (h:J*K=1) (hs:S=A*C-1) :
    J-C=J*((A-K)*C-S) := by
  rw [hs]
  calc
    J-C = J- (J*K)*C := by rw [h,one_mul]
    _ = _ := by noncomm_ring

/-- Exact three-term split in the physical ordered product; the right
leg transpose is an independent parameter, not commuted. -/
theorem two_leg_split {R : Type*} [Ring R] (L L0 K K0 T T0 : R) :
    L*K*T-L0*K0*T0 =
       (L-L0)*K*T+L0*(K-K0)*T+L0*K0*(T-T0) := by
  noncomm_ring

/-- Exact mean current split before dividing by the physical scale. -/
theorem mean_current_split {R : Type*} [AddCommGroup R]
    (Bstar Bmu B0 Lin Jbar : R) :
    Bstar-Jbar=(Bstar-Bmu)+(Bmu-B0-Lin)+(B0+Lin-Jbar) := by abel

theorem rate_mean (a b c : ℚ) (ha:a= -1) (hb:b=1/2) (hc:c=0) :
    a+b+c=-(1/2) := by linarith

theorem local_window_margin (B R : ℕ) (hB:100≤B) (hR:R≤B) :
    R+B+2≤3*B ∧ 6*B+2*B≤8*B ∧ B/2+25*B≤26*B := by omega

#print axioms flat_gradient
#print axioms critical_mean
#print axioms padded_resolvent
#print axioms two_leg_split
#print axioms mean_current_split
#print axioms rate_mean
#print axioms local_window_margin
end CurvedCommonWardC0Matching
