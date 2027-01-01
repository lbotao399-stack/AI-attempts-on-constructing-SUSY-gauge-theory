import TwistPath

/-! Magnetic phase of the three-edge path on the first charged line. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem path_weyl (N : Side) (α : Axis → ℝ) :
    let A := (firstLine N pathLabel α).T
    let q := thetaQ (fluxAngle N)
    A 0 * A 1 = q • (A 1 * A 0) ∧ A 0 * A 2 = q • (A 2 * A 0) ∧
    A 2 * A 3 = q • (A 3 * A 2) ∧ Commute (A 0) (A 3) ∧
    Commute (A 1) (A 2) ∧ Commute (A 1) (A 3) := by
  let A := (firstLine N pathLabel α).T
  obtain ⟨_,_,a,b,c,d,e,f⟩ := path_table
  have charged (i j : Axis) (h : fluxM pathLabel i j = 1) :
      A i * A j = thetaQ (fluxAngle N) • (A j * A i) := by
    have w := magnetic_shift N pathLabel α (0,0) i j
    dsimp only at w
    have q : cartanPhase (strength N * (1:ℤ)) (0,0) = thetaQ (fluxAngle N) := by
      simp [cartanPhase,fluxAngle,thetaQ]
    rw [h,q] at w
    exact w
  have flat (i j : Axis) (h : fluxM pathLabel i j = 0) : Commute (A i) (A j) := by
    have w := magnetic_shift N pathLabel α (0,0) i j
    dsimp only at w
    have q : cartanPhase (strength N * (0:ℤ)) (0,0) = 1 := by simp [cartanPhase]
    rw [h,q,one_smul] at w
    exact w
  exact ⟨charged 0 1 a,charged 0 2 b,charged 2 3 c,
    flat 0 3 d,flat 1 2 e,flat 1 3 f⟩

theorem path_site_weyl (N : Side) (α : Axis → ℝ) :
    let A := fun i => siteHop (N:=N) (angle pathLabel α) (0,0) i
    let q := thetaQ (fluxAngle N)
    A 0 * A 1 = q • (A 1 * A 0) ∧ A 0 * A 2 = q • (A 2 * A 0) ∧
    A 2 * A 3 = q • (A 3 * A 2) ∧ Commute (A 0) (A 3) ∧
    Commute (A 1) (A 2) ∧ Commute (A 1) (A 3) := by
  have h := path_weyl N α
  simp only [firstLine,Commute,SemiconjBy,line_site_hop,op_kron_mul,mul_one,
    ← Matrix.smul_kronecker] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨site_tensor_injective _ _ a,site_tensor_injective _ _ b,
    site_tensor_injective _ _ c,site_tensor_injective _ _ d,
    site_tensor_injective _ _ e,site_tensor_injective _ _ f⟩

#print axioms path_weyl
#print axioms path_site_weyl
end Actual1655.EvenFlux
