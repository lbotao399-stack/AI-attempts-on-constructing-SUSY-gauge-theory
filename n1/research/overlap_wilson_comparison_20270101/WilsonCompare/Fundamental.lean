import IndexTransport.Sign

/-! Use the real SU(2) trace twice before extracting the adjoint coefficients. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
open IndexTransport
namespace WilsonCompare

theorem quadratic (u : SU2) : fundamental u * fundamental u =
    (traceReal (fundamental u):ℂ) • fundamental u - 1 := by
  have h := congrArg (fun X => X * fundamental u) (fundamental_add_star u)
  dsimp only at h
  rw [add_mul,fund_unitaryL,smul_mul_assoc,one_mul] at h
  exact eq_sub_of_add_eq h

theorem conjugates (A B X : Mat2) (s : ℂ) (h : A+B = s • (1:Mat2))
    (p : A*A = s • A - 1) (q : B*B = s • B - 1) :
    A*A*X*(B*B) + B*B*X*(A*A) + (s^2+s^2) • X =
      s^2 • (A*X*B + B*X*A) + (X+X) := by
  have x : A*X + B*X = s • X := by rw [← add_mul,h,smul_mul_assoc,one_mul]
  have y : X*A + X*B = s • X := by rw [← mul_add,h,mul_smul_comm,mul_one]
  rw [p,q]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [show B*X=s • X-A*X from eq_sub_of_add_eq' x,
    show X*B=s • X-X*A from eq_sub_of_add_eq' y]
  simp only [sub_mul,smul_mul_assoc]
  module

end WilsonCompare

#print axioms WilsonCompare.quadratic
#print axioms WilsonCompare.conjugates
