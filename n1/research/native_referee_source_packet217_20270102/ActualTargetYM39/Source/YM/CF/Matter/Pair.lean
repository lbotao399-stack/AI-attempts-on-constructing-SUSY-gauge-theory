import YM.CF.Matter.Form

/-! # The invariant pairing of the adjoint

The adjoint of `SU(2)` is a real representation, so it has an invariant
symmetric bilinear form. In the symmetric-square basis this is `pairing`.

For SU(5) with `10 ⊕ 5̄` no constant invariant form exists, and the pairing
there depends on a unit vector `u` in the defining representation. Here the
pairing is constant. The argument `u` stays in the interface so that the rest of
the proof can be used without change; see `SU.Aux`. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.SU.Pair
open scoped Matrix.Norms.L2Operator Matrix BigOperators Kronecker Topology
attribute [local instance] opCStarAlgebra
open Matrix ExTwo

abbrev V := Aux → ℂ
def e0 : V := basisVec (0:Aux)

/-- The symmetric square of the invariant antisymmetric form of `SU(2)`. -/
def pairing : Op Sheet := !![0,0,1;0,-1,0;1,0,0]
lemma pairing_trans : pairingᵀ=pairing := by ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma pairing_star : star pairing=pairing := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pairing,Matrix.star_apply]
lemma pairing_sq : pairing*pairing=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pairing,Matrix.mul_apply,Fin.sum_univ_succ]
lemma pairing_det : pairing.det=1 := by rw [Matrix.det_fin_three]; simp [pairing]
lemma pairing_mem : pairing ∈ unitary (Op Sheet) := by constructor <;> rw [pairing_star,pairing_sq]
/-- Invariance up to the square of the determinant, for every 2 × 2 matrix. -/
lemma pairing_cong (A : Op F) : each A*pairing*(each A)ᵀ=A.det^2 • pairing := by
  have h := rt_sq
  rw [Matrix.det_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [each,pairing,Matrix.mul_apply,Fin.sum_univ_succ] <;> first
      | ring1
      | linear_combination (-(A 0 0*A 0 1)^2)*h
      | linear_combination (-(A 0 0*A 0 1*A 1 0*A 1 1))*h
      | linear_combination (A 0 0*A 0 1*A 1 0*A 1 1)*h
      | linear_combination (2*A 0 0*A 0 1*A 1 0*A 1 1)*h
      | linear_combination (-(A 1 0*A 1 1)^2)*h

def pairM (_u : V) : Op Sheet := pairing
lemma pairM_cong (g:E) (u:V) :
    pairM ((aux g)*ᵥ u) = each (fund g) * pairM u * (each (fund g))ᵀ := by
  unfold pairM; rw [pairing_cong,fund_det,one_pow,one_smul]
lemma pair_laws (u : Ket Aux) (_h : ‖u‖=1) :
    let M := pairM u.ofLp; Mᵀ=M ∧ M.det=1 ∧ M ∈ unitary (Op Sheet) :=
  ⟨pairing_trans,pairing_det,pairing_mem⟩

def fullM (u : Ket Aux) : Op Slot := (1:Op (Fin 1)) ⊗ₖ pairM u.ofLp
lemma full_laws (u : Ket Aux) (h : ‖u‖=1) :
    let M := fullM u; Mᵀ=M ∧ M.det=1 ∧ M ∈ unitary (Op Slot) := by
  obtain ⟨hl,hk,hc⟩ := pair_laws u h
  dsimp only; unfold fullM
  constructor
  · rw [← kroneckerMap_transpose,hl,transpose_one]
  refine ⟨?_,Matrix.kronecker_mem_unitary (unitary _).one_mem hc⟩
  rw [Matrix.det_kronecker,det_one,hk]; norm_num
lemma full_cong (g:E) (u:Ket Aux) : fullM (acts (aux g) u) =
    (matter g).val*fullM u*(matter g).valᵀ := by
  simp only [fullM,matter_matrix,triple,← kroneckerMap_transpose, transpose_one, op_kron_mul,mul_one]
  rw [show (acts (aux g) u).ofLp = (aux g) *ᵥ u.ofLp from rfl,pairM_cong]
lemma full_cont : Continuous fullM := by unfold fullM pairM; exact continuous_const
lemma full_uniform : UniformContinuousOn fullM {u | ‖u‖=1} :=
  (show IsCompact _ by
    rw [show {u : Ket Aux | ‖u‖=1}=Metric.sphere 0 1 by ext; simp]; exact isCompact_sphere ..).uniformContinuousOn_of_continuous full_cont.continuousOn
end YM.CF.SU.Pair
