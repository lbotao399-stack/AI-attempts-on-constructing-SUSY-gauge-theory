import TwistChange

/-! Joint action of a site basis and a spin basis on the signed Wilson kernel. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem twist_tensor_unit (X : Op (Site N)) (Y : Op SpinIdx)
    (hx : X ∈ unitary (Op (Site N))) (hy : Y ∈ unitary (Op SpinIdx)) :
    X ⊗ₖ (Y ⊗ₖ (1:Op (Fin 1))) ∈ unitary (Op (LineSite N)) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  simp only [op_star_kron,star_one,op_kron_mul,hx.2,hy.2,mul_one,Matrix.one_kronecker_one]

theorem twist_tensor_spin (X : Op (Site N)) (Y G K : Op SpinIdx) (h : G * Y = Y * K) :
    spin N (Fin 1) G * (X ⊗ₖ (Y ⊗ₖ (1:Op (Fin 1)))) =
    (X ⊗ₖ (Y ⊗ₖ (1:Op (Fin 1)))) * spin N (Fin 1) K := by
  simp only [spin,jump_replicate,op_kron_mul,one_mul,mul_one,h]

theorem twist_tensor (W V : WilsonFrame (LineSite N)) (P Q : Axis → Op (Site N))
    (G K : Axis → Op SpinIdx)
    (wT : ∀ i, W.T i = P i ⊗ₖ (1:Op ScalarSpin))
    (vT : ∀ i, V.T i = Q i ⊗ₖ (1:Op ScalarSpin))
    (wG : ∀ i, W.gamma i = spin N (Fin 1) (G i))
    (vG : ∀ i, V.gamma i = spin N (Fin 1) (K i))
    (wC : W.chir = spin N (Fin 1) grading)
    (vC : V.chir = spin N (Fin 1) grading)
    (X : Op (Site N)) (Y : Op SpinIdx)
    (hx : X ∈ unitary (Op (Site N))) (hy : Y ∈ unitary (Op SpinIdx))
    (site : ∀ i, P i * X = X * Q i) (spinor : ∀ i, G i * Y = Y * K i)
    (graded : grading * Y = Y * grading) :
    ∃ Z : Op (LineSite N), Z ∈ unitary (Op (LineSite N)) ∧
      W.H * Z = Z * V.H ∧ W.chir * Z = Z * V.chir := by
  let Z : Op (LineSite N) := X ⊗ₖ (Y ⊗ₖ (1:Op (Fin 1)))
  have t (i) : W.T i * Z = Z * V.T i := by
    simp only [Z,wT,vT,op_kron_mul,one_mul,mul_one,site]
  have g (i) : W.gamma i * Z = Z * V.gamma i := by
    rw [wG,vG]
    exact twist_tensor_spin X Y _ _ (spinor i)
  have c : W.chir * Z = Z * V.chir := by
    rw [wC,vC]
    exact twist_tensor_spin X Y _ _ graded
  exact ⟨Z,twist_tensor_unit X Y hx hy,across_kernel W V Z t g c,c⟩

#print axioms twist_tensor_unit
#print axioms twist_tensor_spin
#print axioms twist_tensor
end Actual1655.EvenFlux
