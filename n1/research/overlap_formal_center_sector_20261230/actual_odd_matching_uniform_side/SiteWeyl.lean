import MatchingSquare

/-! Remove the spin identity from the exact signed shifts. The resulting
site matrices retain the AP signs and the same oriented phase. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem site_tensor_injective {I : Type} (X Y : Op I)
    (e : X ⊗ₖ (1:Op ScalarSpin) = Y ⊗ₖ (1:Op ScalarSpin)) : X = Y := by
  ext i j
  have a := congrArg (fun M : Op (I × ScalarSpin) => M (i,0,0) (j,0,0)) e
  simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one] using a

theorem site_unitary (φ : Edge (Site N) → ℝ) (c : Slot) (i : Axis) :
    siteHop φ c i ∈ unitary (Op (Site N)) := by
  have h := (lineFrame φ c).shiftU i
  rw [line_site_hop] at h
  apply Matrix.mem_unitaryGroup_iff.mpr
  apply site_tensor_injective
  have e := h.2
  rw [op_star_kron,star_one,op_kron_mul,mul_one] at e
  rwa [Matrix.one_kronecker_one]

theorem oriented_site_hop (N : Side) (m : Matching) (α : Axis → ℝ) (i : Axis) :
    (oriented N m α).T i =
      siteHop (N:=N) (angle (pairedLabel m) α) (0,0) (axesOrder m i) ⊗ₖ (1:Op ScalarSpin) :=
  line_site_hop _ _ _

theorem site_pair_at (N : Side) (m : Matching) (α : Axis → ℝ) (i j : Axis)
    (pair : fluxM (pairedLabel m) (axesOrder m i) (axesOrder m j) = 1) :
    let A := fun k => siteHop (N:=N) (angle (pairedLabel m) α) (0,0) (axesOrder m k)
    A i * A j = thetaQ (fluxAngle N) • (A j * A i) := by
  have h := pair_at N m α i j pair
  simp only [oriented_site_hop,op_kron_mul,mul_one] at h
  apply site_tensor_injective
  rw [Matrix.smul_kronecker]
  exact h

theorem site_cross_at (N : Side) (m : Matching) (α : Axis → ℝ) (i j : Axis)
    (cross : fluxM (pairedLabel m) (axesOrder m i) (axesOrder m j) = 0) :
    let A := fun k => siteHop (N:=N) (angle (pairedLabel m) α) (0,0) (axesOrder m k)
    A i * A j = A j * A i := by
  have h := oriented_cross m α N i j cross
  simp only [oriented_site_hop,op_kron_mul,mul_one] at h
  exact site_tensor_injective _ _ h

theorem site_weyl (N : Side) (m : Matching) (α : Axis → ℝ) :
    let A := fun k => siteHop (N:=N) (angle (pairedLabel m) α) (0,0) (axesOrder m k)
    let q := thetaQ (fluxAngle N)
    A 0 * A 1 = q • (A 1 * A 0) ∧ A 2 * A 3 = q • (A 3 * A 2) ∧
    A 0 * A 2 = A 2 * A 0 ∧ A 0 * A 3 = A 3 * A 0 ∧
    A 1 * A 2 = A 2 * A 1 ∧ A 1 * A 3 = A 3 * A 1 := by
  obtain ⟨_,a,b,c,d,e,f⟩ := paired_table m
  exact ⟨site_pair_at N m α 0 1 a,site_pair_at N m α 2 3 b,
    site_cross_at N m α 0 2 c,site_cross_at N m α 0 3 d,
    site_cross_at N m α 1 2 e,site_cross_at N m α 1 3 f⟩

#print axioms site_tensor_injective
#print axioms site_unitary
#print axioms oriented_site_hop
#print axioms site_pair_at
#print axioms site_cross_at
#print axioms site_weyl
end Actual1655.EvenFlux
