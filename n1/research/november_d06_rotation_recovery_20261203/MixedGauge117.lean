import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite algebra for the literal mixed gauge isolated source. No analytic
physical transfer theorem or hard-clock estimate is axiomatized here. -/
namespace D06R117MixedGauge

theorem one_side_composition {R : Type*} [Ring R] (P M C V Vadj : R)
    (hV : V=P*M) (hadj : Vadj= -(M*P)) (hMC : M*C=C*M) :
    V*C-C*Vadj=P*M*C+M*C*P := by
  rw [hV, hadj]
  calc
    P*M*C-C*(-(M*P))=P*M*C+(C*M)*P := by noncomm_ring
    _=_ := by rw [← hMC]

theorem four_side_product {R : Type*} [Ring R] (A B C D K : R) :
    (A+B)*K*(C+D) = A*K*C+A*K*D+B*K*C+B*K*D := by
    noncomm_ring

theorem shared_cut {R : Type*} [Ring R] (P Q K M C N D : R)
    (hPK : P*K=K*P) :
    (M*C*P)*K*(Q*N*D)=M*C*K*(P*Q*N*D) := by
  calc
    _ = M*C*(P*K)*(Q*N*D) := by noncomm_ring
    _ = _ := by rw [hPK]; noncomm_ring

theorem disjoint_simultaneous {R : Type*} [Ring R] (a b aa bb : R)
    (h : bb*aa=aa*bb) :
    a*b+a*bb+b*aa+bb*aa-(a+aa)*(b+bb)=b*aa-aa*b := by
  rw [h]
  noncomm_ring

theorem rotation_sign {R : Type*} [Ring R] (I L Rr : R)
    (hI : I*I= -1) (hL : L*I=I*L) :
    (I*L)*(I*Rr)= -(L*Rr) := by
  calc
    _= I*(L*I)*Rr := by noncomm_ring
    _=(I*I)*L*Rr := by rw [hL]; noncomm_ring
    _=_ := by rw [hI]; noncomm_ring

theorem local_row_cost (a b : ℝ) : 2*|a*b|<=a^2+b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

theorem common_cell_factor (x y : ℝ) (h : x^2+y^2=1) :
    (1+x)^2+y^2<=4 := by
  have hx: x<=1 := by nlinarith [sq_nonneg y]
  nlinarith

#print axioms one_side_composition
#print axioms four_side_product
#print axioms shared_cut
#print axioms disjoint_simultaneous
#print axioms rotation_sign
#print axioms local_row_cost
#print axioms common_cell_factor
end D06R117MixedGauge
