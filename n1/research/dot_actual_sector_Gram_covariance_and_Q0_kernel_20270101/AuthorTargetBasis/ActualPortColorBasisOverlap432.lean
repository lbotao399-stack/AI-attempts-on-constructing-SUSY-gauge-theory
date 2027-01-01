import YM.CF.Lattice.Overlap
import YM.CF.Operator.Commute

/-! A unitary change of color basis commutes with the literal native
Wilson kernel and overlap construction, for every seam, gauge link
field, and periodic lattice. This is an operator identity, not an
asymptotic assertion or a statement about a different gauge law. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator Matrix Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 3000000
variable {N:Side}{K n:Type*}[Group K][Fintype n][DecidableEq n][Nonempty n]

def actualPortColorChange432 (N:Side)(P:UNI n) : UNI (Tx N n) :=
  ⟨jump (Equiv.refl (Site N)) (fun _ => (1:Op SpinIdx) ⊗ₖ P.val),
    jump_unitary _ _ (fun _=>Matrix.kronecker_mem_unitary (unitary _).one_mem P.property)⟩

theorem actualPortColorChangeShift432 (P:UNI n)(R S:K→* UNI n)
    (h:∀g,(S g).val=twist P (R g).val)
    (U:RLink N K)(cut:Site N)(i:Axis) :
    twist (actualPortColorChange432 N P) (shift R U cut i)=shift S U cut i := by
  rw [twist_formula]
  unfold actualPortColorChange432 shift
  dsimp only
  rw [jump_star,jump_mul,jump_mul]
  simp only [Equiv.refl_symm,Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply]
  congr 1
  funext x
  unfold hop color
  simp only [op_star_kron,star_one,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,op_kron_mul,one_mul]
  rw [h,twist_formula]

theorem actualPortColorChangeSpin432 (P:UNI n)(A:Op SpinIdx):
    twist (actualPortColorChange432 N P) (spin N n A)=spin N n A := by
  rw [twist_formula]
  unfold actualPortColorChange432 spin
  dsimp only
  rw [jump_star,jump_mul,jump_mul]
  simp only [Equiv.refl_symm,Equiv.refl_trans,Equiv.refl_apply]
  congr 1
  funext x
  simp only [op_star_kron,star_one,op_kron_mul,one_mul,mul_one,P.property.2]

theorem actualPortColorChangePolar432 {n:Type*}[Fintype n][DecidableEq n][Nonempty n]
    (P:UNI n)(A:Op n)(h:Safe A):
    twist P (polarity A)=polarity (twist P A) := by
  have he:=projector_twist h P
  unfold projector at he
  rw [map_smul,map_add,map_one] at he
  have h2:=congrArg (fun X:Op n => (2:ℝ) • X) he
  simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,add_left_cancel_iff] using h2

end
end Paper
#print axioms Paper.actualPortColorChangeShift432
#print axioms Paper.actualPortColorChangeSpin432
#print axioms Paper.actualPortColorChangePolar432
