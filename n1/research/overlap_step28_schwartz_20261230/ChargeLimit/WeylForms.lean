import ChargeLimit.VectorMomentum
import ChargeLimit.Covariance
import ChargeLimit.ClosedSpin

/-! Covariance of the two charge forms *before* either
supersymmetry algebra identity has been imposed. -/
noncomputable section
open Paper Complex Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Frames
open Pauli

def contract (a b : Fin 2 → ℂ) (M : Pauli.M) :=
  ∑ i, ∑ j, a i * b j * M i j

lemma contract_apply (A : Spin) (M : Pauli.M) (α β : Fin 2) :
    (A.val * M * A.valᴴ) α β = contract (A.val α) (star (A.val β)) M := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [contract,Matrix.mul_apply,Matrix.conjTranspose_apply,Pi.star_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma contract_forms {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y z w : Fin 2 → H) (a b : Fin 2 → ℂ) :
    ⟪∑ i, star (a i) • x i,∑ j, b j • y j⟫_ℂ +
    ⟪∑ j, star (b j) • z j,∑ i, a i • w i⟫_ℂ =
      contract a b (Matrix.of fun i j => ⟪x i,y j⟫_ℂ + ⟪z j,w i⟫_ℂ) := by
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,contract,Matrix.of_apply,
    starRingEnd_apply,star_star,Finset.mul_sum]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {T : QuantumTheory} {W : IsWightman T} {z y : ℂ} {c : conserved T z y}
  {Q S : Charge T}

def cross (Q S : Charge T) (u v : T.domain) : M :=
  Matrix.of fun i j => ⟪S i u,S j v⟫_ℂ + ⟪Q j u,Q i v⟫_ℂ

def same (Q S : Charge T) (u v : T.domain) : M :=
  Matrix.of fun i j => ⟪S i u,Q j v⟫_ℂ + ⟪S j u,Q i v⟫_ℂ

variable (D : WordDomain W) (p : LimitPair (kin W) c Q S)

include D p

lemma move_Q (A : Spin) (α : Fin 2) (u : T.domain) :
    T.poincare 0 A (Q α u) = ∑ i, (A⁻¹).val α i • Q i (act (kin W) 0 A u) :=
  p.covariant D (spin_law (kin W) c) _ _ _ _ _ rfl

lemma move_S (A : Spin) (α : Fin 2) (u : T.domain) :
    T.poincare 0 A (S α u) = ∑ i, star ((A⁻¹).val α i) • S i (act (kin W) 0 A u) := by
  have hh (b : T.domain) : T.poincare 0 A (Q α b) =
      combination Q (spinRow A α) (act (kin W) 0 A b) := by
    simp only [combination,LinearMap.sum_apply,LinearMap.smul_apply,spinRow]
    exact move_Q D p A α b
  have he : T.poincare 0 A (S α u) =
      combination S (star (spinRow A α)) (act (kin W) 0 A u) := by
    apply (domain_dense (base W)).eq_of_inner_left ℂ
    intro x hx
    let v : T.domain := undo (kin W) 0 A ⟨x,hx⟩
    have h : x = (act (kin W) 0 A v:T.H) :=
      congrArg T.domain.subtype (act_undo (kin W) 0 A ⟨x,hx⟩).symm
    rw [h,combination_adjoint p.adjoint,← hh,act_val,act_val,
      (T.poincare 0 A).inner_map_map,(T.poincare 0 A).inner_map_map,p.adjoint]
  simpa only [combination,LinearMap.sum_apply,LinearMap.smul_apply,Pi.star_apply,spinRow] using he

theorem cross_transform (A : Spin) (u v : T.domain) (α β : Fin 2) :
    cross Q S u v α β = contract ((A⁻¹).val α) (star ((A⁻¹).val β))
      (cross Q S (act (kin W) 0 A u) (act (kin W) 0 A v)) := by
  rw [cross,Matrix.of_apply]
  rw [← (T.poincare 0 A).inner_map_map (S α u) (S β v),
    ← (T.poincare 0 A).inner_map_map (Q β u) (Q α v),
    move_S D p,move_S D p,move_Q D p,move_Q D p]
  let a := act (kin W) 0 A u
  let b := act (kin W) 0 A v
  simpa only [Pi.star_apply,star_star] using! contract_forms
    (fun i => S i a) (fun i => S i b) (fun i => Q i a) (fun i => Q i b)
      ((A⁻¹).val α) (star ((A⁻¹).val β))

theorem same_transform (A : Spin) (u v : T.domain) (α β : Fin 2) :
    same Q S u v α β = contract ((A⁻¹).val α) ((A⁻¹).val β)
      (same Q S (act (kin W) 0 A u) (act (kin W) 0 A v)) := by
  rw [same,Matrix.of_apply]
  rw [← (T.poincare 0 A).inner_map_map (S α u) (Q β v),
    ← (T.poincare 0 A).inner_map_map (S β u) (Q α v),
    move_S D p,move_S D p,move_Q D p,move_Q D p]
  let a := act (kin W) 0 A u
  let b := act (kin W) 0 A v
  exact contract_forms (fun i => S i a) (fun i => Q i b) (fun i => S i a) (fun i => Q i b)
    ((A⁻¹).val α) ((A⁻¹).val β)

end ChargeLimit.Physical.Frames
