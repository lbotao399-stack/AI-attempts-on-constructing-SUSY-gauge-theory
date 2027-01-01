import TwistClock

/-! Lift a site change of basis without modifying the spinor or charge conventions. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem twist_spin (X : Op (Site N)) (H : Op SpinIdx) :
    spin N (Fin 1) H * (X ⊗ₖ (1:Op ScalarSpin)) =
    (X ⊗ₖ (1:Op ScalarSpin)) * spin N (Fin 1) H := by
  rw [spin,jump_replicate,op_kron_mul,op_kron_mul,one_mul,mul_one,one_mul,mul_one]

theorem twist_lift_unit (X : Op (Site N)) (hx : X ∈ unitary (Op (Site N))) :
    (X ⊗ₖ (1:Op ScalarSpin)) ∈ unitary (Op (LineSite N)) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [op_star_kron,star_one,op_kron_mul,hx.2,mul_one,Matrix.one_kronecker_one]

theorem twist_lift (n : ℕ) (even : N.val = 2*n)
    (P : Axis → Op (Site N)) (pu : ∀ i, P i ∈ unitary (Op (Site N)))
    (period : ∀ i, P i^(N.val^2) = 1)
    (rel : TwistRelations P (thetaQ (fluxAngle N)))
    (W : WilsonFrame (LineSite N))
    (shift : ∀ i, W.T i = P i ⊗ₖ (1:Op ScalarSpin))
    (gamma : ∀ i, W.gamma i = spin N (Fin 1) (gammaOp i))
    (chir : W.chir = spin N (Fin 1) grading) :
    let M := firstLine N (pairedLabel .direct) 0
    ∃ X : Op (LineSite N), X ∈ unitary (Op (LineSite N)) ∧
      (∀ i, (untwist W).T i * X = X * M.T i) ∧
      (∀ i, W.gamma i * X = X * M.gamma i) ∧ W.chir * X = X * M.chir ∧
      (untwist W).H * X = X * M.H := by
  let M := firstLine N (pairedLabel .direct) 0
  obtain ⟨X,hx,u,v,s,t⟩ := twist_site N n even P pu period rel
  let Y := X ⊗ₖ (1:Op ScalarSpin)
  have a (i) : (untwist W).T i * Y = Y * M.T i := by
    rw [untwist_T,shift,shift,shift]
    fin_cases i <;> simp [Y,M,firstLine,line_site_hop,op_star_kron,op_kron_mul,u,v,s,t]
  have b (i) : W.gamma i * Y = Y * M.gamma i := by
    rw [gamma]
    exact twist_spin X _
  have c : W.chir * Y = Y * M.chir := by
    rw [chir]
    exact twist_spin X _
  exact ⟨Y,twist_lift_unit X hx,a,b,c,across_kernel (untwist W) M Y a b c⟩

theorem path_equiv (N : Side) (n : ℕ) (even : N.val = 2*n) :
    let P := firstLine N pathLabel 0
    let M := firstLine N (pairedLabel .direct) 0
    ∃ X : Op (LineSite N), X ∈ unitary (Op (LineSite N)) ∧
      (∀ i, (untwist P).T i * X = X * M.T i) ∧
      (∀ i, P.gamma i * X = X * M.gamma i) ∧ P.chir * X = X * M.chir ∧
      (untwist P).H * X = X * M.H :=
  twist_lift n even _ (fun i => site_unitary _ _ i) (site_period n even pathLabel)
    (path_site_weyl N 0) (firstLine N pathLabel 0) (fun i => line_site_hop _ _ i)
    (fun _ => rfl) rfl

#print axioms twist_spin
#print axioms twist_lift_unit
#print axioms twist_lift
#print axioms path_equiv
end Actual1655.EvenFlux
