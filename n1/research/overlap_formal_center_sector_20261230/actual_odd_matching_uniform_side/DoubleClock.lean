import JointClock

/-! Algebraic two-clock reduction. Columns are the orbit of a joint
fixed vector. The four intertwining equations retain the orientation. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ}

theorem double_clock (U V S T : Op I) (q : ℂ) (prim : IsPrimitiveRoot q (n+1))
    (card : Fintype.card I = (n+1)^2)
    (hu : U ∈ unitary (Op I)) (hv : V ∈ unitary (Op I))
    (hs : S ∈ unitary (Op I)) (ht : T ∈ unitary (Op I))
    (uv : U*V = q • (V*U)) (st : S*T = q • (T*S))
    (us : Commute U S) (ut : Commute U T) (vs : Commute V S) (vt : Commute V T)
    (uc : U^(n+1) = 1) (vc : V^(n+1) = 1) (sc : S^(n+1) = 1) (tc : T^(n+1) = 1) :
    ∃ B : Matrix I (Fin (n+1) × Fin (n+1)) ℂ, B*Bᴴ = 1 ∧ Bᴴ*B = 1 ∧
      U*B = B*(clockD n q ⊗ₖ (1:Op (Fin (n+1)))) ∧
      V*B = B*(cycleS n ⊗ₖ (1:Op (Fin (n+1)))) ∧
      S*B = B*((1:Op (Fin (n+1))) ⊗ₖ clockD n q) ∧
      T*B = B*((1:Op (Fin (n+1))) ⊗ₖ cycleS n) := by
  obtain ⟨w,uw,sw,nw⟩ := paired_seed U V S T q prim hu hv hs ht uv st us ut uc sc
  let f (i j : Fin (n+1)) := V^i.val *ᵥ (T^j.val *ᵥ w)
  let B : Matrix I (Fin (n+1) × Fin (n+1)) ℂ :=
    Matrix.of fun x ij => f ij.1 ij.2 x
  have e (i j) : U *ᵥ f i j = q ^ i.val • f i j := by
    have a : U *ᵥ (T^j.val *ᵥ w) = (1:ℂ) • (T^j.val *ᵥ w) := by
      rw [mulVec_mulVec,(ut.pow_right _).eq,← mulVec_mulVec,uw,one_smul]
    simpa only [mul_one] using plane_orbit U V q 1 _ uv a i.val
  have g (i j) : S *ᵥ f i j = q ^ j.val • f i j := by
    unfold f
    rw [mulVec_mulVec,(vs.symm.pow_right _).eq,← mulVec_mulVec,
      plane_orbit S T q 1 w st (by rw [sw,one_smul]),mul_one,Matrix.mulVec_smul]
  have nf (i j) : star (f i j) ⬝ᵥ f i j = 1 := by
    unfold f
    rw [plane_isometry _ (pow_mem hv _),plane_isometry _ (pow_mem ht _),nw]
  have gram : Bᴴ * B = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change star (f i j) ⬝ᵥ f k l = _
    rw [Matrix.one_apply]
    by_cases a : i = k
    · subst k
      by_cases b : j = l
      · subst l; rw [if_pos rfl,nf]
      rw [if_neg (by simp [b])]
      exact plane_orthogonal S hs _ _ _ _ (g i j) (g i l) (nf i j)
        (fun he => b (Fin.ext (prim.pow_inj j.isLt l.isLt he)))
    rw [if_neg (by simp [a])]
    exact plane_orthogonal U hu _ _ _ _ (e i j) (e k l) (nf i j)
      (fun he => a (Fin.ext (prim.pow_inj i.isLt k.isLt he)))
  have co : B * Bᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _
    (by simp [card,sq])).mpr gram
  have add1 (i j) : V *ᵥ f i j = f (i+1) j := by
    unfold f
    rw [mulVec_mulVec,← pow_succ',Fin.val_add_one]
    split
    · subst i; rw [Fin.val_last,vc,pow_zero]
    rfl
  have add2 (i j) : T *ᵥ f i j = f i (j+1) := by
    unfold f
    rw [mulVec_mulVec,(vt.symm.pow_right _).eq,← mulVec_mulVec]
    congr 1
    rw [mulVec_mulVec,← pow_succ',Fin.val_add_one]
    split
    · subst j; rw [Fin.val_last,tc,pow_zero]
    rfl
  refine ⟨B,co,gram,?_,?_,?_,?_⟩
  · ext x ⟨i,j⟩
    change (U *ᵥ f i j) x = _
    rw [e]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,clockD,Matrix.diagonal_apply,
      Matrix.one_apply,B,mul_comm]
  · ext x ⟨i,j⟩
    change (V *ᵥ f i j) x = _
    rw [add1]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,cycleS,Matrix.one_apply,B]
  · ext x ⟨i,j⟩
    change (S *ᵥ f i j) x = _
    rw [g]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,clockD,Matrix.diagonal_apply,
      Matrix.one_apply,B,mul_comm]
  · ext x ⟨i,j⟩
    change (T *ᵥ f i j) x = _
    rw [add2]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,cycleS,Matrix.one_apply,B]

#print axioms double_clock
end Actual1655.EvenFlux
