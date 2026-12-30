import OddMinimal

/-! A full signed coordinate cycle contributes both the AP sign and an
integer-flux phase. Its Nth power is trivial at even N, zero offset. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def siteFactor (φ : Edge (Site N) → ℝ) (c : Slot) (i : Axis) (x : Site N) : ℂ :=
  seam (anticut N) x i * cartanPhase (φ (x,i)) c

theorem hop_at (φ : Edge (Site N) → ℝ) (c : Slot) (i : Axis)
    (v : Site N → ℂ) (x : Site N) :
    (siteHop φ c i *ᵥ v) x = siteFactor φ c i x * v (x + step i) := by
  simp [Matrix.mulVec,dotProduct,siteHop,ite_mul,siteFactor]

theorem power_at (φ : Edge (Site N) → ℝ) (c : Slot) (i : Axis) (k : ℕ)
    (v : Site N → ℂ) (x : Site N) :
    ((siteHop φ c i)^k *ᵥ v) x =
      (∏ j ∈ Finset.range k, siteFactor φ c i (x + j • step i)) * v (x + k • step i) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec,ih,hop_at,Finset.prod_range_succ,
      succ_nsmul,← add_assoc,mul_assoc]

theorem period_product (p : Site N → ℂ) (x : Site N) (i : Axis) :
    (∏ j ∈ Finset.range N.val, p (x + j • step i)) =
    ∏ t : Per N, p (Function.update x i t) := by
  apply Finset.prod_bij (fun (j : ℕ) _ => x i + (j : Per N))
  · intro j _
    exact Finset.mem_univ _
  · intro j hj k hk eq
    have h : (j : Per N) = k := add_left_cancel eq
    have r := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)] at r
    exact r
  · intro t _
    refine ⟨(t - x i).val,Finset.mem_range.mpr (ZMod.val_lt _),?_⟩
    rw [ZMod.natCast_zmod_val,add_sub_cancel]
  intro j _
  apply congrArg p
  funext a
  by_cases eq : a = i
  · subst a
    simp [nsmul_eq_mul]
  simp [step_apply,eq]

theorem signed_cycle (l : Label) (i : Axis) (c : Slot) :
    (siteHop (N:=N) (angle l 0) c i) ^ N.val =
      Matrix.diagonal (fun x : Site N => -cartanPhase (cycleAngle l 0 x i) c) := by
  apply Matrix.mulVec_injective
  funext v x
  have vanish : N.val • (step i : Site N) = 0 := by
    funext a
    simp [Pi.smul_apply,nsmul_eq_mul,Per]
  rw [power_at,period_product,vanish,add_zero,Matrix.mulVec_diagonal]
  unfold siteFactor cycleAngle
  rw [magnetic_cycle]

theorem winding_phase (l : Label) (x : Site N) (i : Axis) :
    cartanPhase (cycleAngle l 0 x i) (0,0) ^ N.val = 1 := by
  let k : ℤ := ∑ j, fluxM l j i * ((x j).val:ℤ)
  have a : cycleAngle l 0 x i = Real.pi / (N.val:ℝ) * k := by
    simp [cycleAngle,k]
  have nz : (N.val:ℂ) ≠ 0 := by exact_mod_cast (nPos N).ne'
  rw [a]
  change Complex.exp (-(2:ℂ) * ((Real.pi / (N.val:ℝ) * k:ℝ):ℂ) * Complex.I) ^ N.val = 1
  rw [← Complex.exp_nat_mul]
  convert! Complex.exp_int_mul_two_pi_mul_I (-k) using 2
  push_cast
  field_simp

theorem site_period (n : ℕ) (even : N.val = 2*n) (l : Label) (i : Axis) :
    (siteHop (N:=N) (angle l 0) (0,0) i) ^ (N.val^2) = 1 := by
  rw [sq,pow_mul,signed_cycle,Matrix.diagonal_pow,← Matrix.diagonal_one]
  congr 1
  funext x
  have h : Even N.val := ⟨n,by omega⟩
  rw [Pi.pow_apply,h.neg_pow,winding_phase]

#print axioms hop_at
#print axioms power_at
#print axioms period_product
#print axioms signed_cycle
#print axioms winding_phase
#print axioms site_period
end Actual1655.EvenFlux
