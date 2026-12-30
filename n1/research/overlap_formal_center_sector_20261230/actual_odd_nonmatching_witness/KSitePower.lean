import KSite

/-! The half-phase cancels the sign in a power of two noncommuting magnetic translations. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem k_power (U V : Op I) (p : ℂ) (h : V * U = p^2 • (U * V)) (k : ℕ) :
    (p • (U * V)) ^ k = p^(k^2) • (U^k * V^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,smul_mul_assoc,mul_smul_comm,← mul_assoc (U ^ k * V ^ k),
      mul_assoc (U ^ k),move_pow h,mul_smul_comm,smul_mul_assoc,← mul_assoc (U ^ k),
      mul_assoc (U ^ k * U),← pow_succ,← pow_succ,smul_smul,smul_smul,← pow_mul]
    congr 1
    rw [show (k+1)^2 = k^2 + (1 + 2*k) by ring,pow_add,pow_add,pow_one,mul_assoc]

theorem k_power_period (U V : Op I) (p : ℂ) (h : V * U = p^2 • (U * V))
    (m : ℕ) (even : Even m) (order : (p^2)^m = 1) (a : U^m = 1) (b : V^m = 1) :
    (p • (U * V))^m = 1 := by
  rw [k_power U V p h,a,b,mul_one]
  obtain ⟨r,hr⟩ := even
  have e : m^2 = 2*m*r := by rw [hr]; ring
  rw [e,pow_mul,pow_mul,order,one_pow,one_smul]

def kHalf (N : Side) : ℂ := cartanPhase (kOffset N 2 / (2*N.val)) (0,0)

theorem k_half_square (N : Side) : kHalf N ^ 2 = thetaQ (fluxAngle N) := by
  rw [kHalf,sq,← cartan_phase_add]
  have h : kOffset N 2 / (2*N.val) + kOffset N 2 / (2*N.val) = strength N := by
    simp only [kOffset,if_true,strength]
    have nz := (nPos N).ne'
    field_simp
    ring
  rw [h]
  simp [cartanPhase,thetaQ,fluxAngle]

theorem k_offset_site (N : Side) (i : Axis) :
    let A := siteHop (N:=N) (angle fullLabel 0) (0,0)
    siteHop (N:=N) (angle fullLabel (kOffset N)) (0,0) i =
      if i = 2 then kHalf N • A i else A i := by
  have h (x : Site N) : angle fullLabel (kOffset N) (x,i) =
      angle fullLabel 0 (x,i) + kOffset N i / (2*N.val) := by simp [angle]
  ext x y
  by_cases e : i = 2
  · subst i
    simp only [if_true,siteHop,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,h,
      cartan_phase_add,kHalf,mul_ite,mul_zero]
    split <;> ring
  simp only [if_neg e,siteHop,Matrix.of_apply,h,kOffset,zero_div,add_zero]

#print axioms k_power
#print axioms k_power_period
#print axioms k_half_square
#print axioms k_offset_site
end Actual1655.EvenFlux
