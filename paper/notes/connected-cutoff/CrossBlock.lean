import BoundarySeam
import PlaneTransfer

/-! # Site-diagonal spin-colour factors at a reflection plane -/

namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Mir
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+}

def planeBlock (k : ℕ) (S : Op (Fin 4)) (V : Lattice N → SU2) : FieldOp N :=
  Matrix.of fun p q => if p.1 = q.1 ∧ (q.1 3).val = k then
    S p.2.1 q.2.1 * adjoint (V q.1) p.2.2 q.2.2 else 0

theorem planeBlock_continuous (k : ℕ) (S : Op (Fin 4)) {D : Type*} [TopologicalSpace D]
    (V : D → Lattice N → SU2) (h : ∀ x, Continuous fun X => V X x) :
    Continuous fun X => planeBlock k S (V X) := by
  refine continuous_matrix fun p q => ?_
  simp only [planeBlock,Matrix.of_apply]
  split_ifs
  · exact continuous_const.mul ((adjoint_continuous.comp (h q.1)).matrix_elem _ _)
  · exact continuous_const

theorem planeBlock_support (k : ℕ) (hk : k < N.val/2) (S : Op (Fin 4)) (V : Lattice N → SU2) :
    cutM (timeSide N) * planeBlock k S V = planeBlock k S V := by
  ext p q
  simp only [cutM,diagonal_mul,planeBlock,Matrix.of_apply,mem_timeSide]
  by_cases h : p.1 = q.1 ∧ (q.1 3).val = k
  · rw [if_pos h,if_pos (by rw [h.1,h.2];exact hk),one_mul]
  · rw [if_neg h,mul_zero]

private theorem inverse_adjoint (g : SU2) : adjoint g⁻¹ = star (adjoint g) := by
  have h : adjoint g * adjoint g⁻¹ = 1 := by
    rw [← adjoint_mul,mul_inv_cancel,adjoint_one]
  calc
    _ = star (adjoint g) * (adjoint g * adjoint g⁻¹) := by
      rw [← mul_assoc,mem_unitaryGroup_iff'.mp (adjoint_unitary g),one_mul]
    _ = _ := by rw [h,mul_one]

theorem planeBlock_pair (k : ℕ) (S : Op (Fin 4)) (hs : S * star S = S)
    (V W : Lattice N → SU2) :
    planeBlock k S V * star (planeBlock k S W) =
      planeBlock k S (fun x => V x * (W x)⁻¹) := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.star_apply,planeBlock,Matrix.of_apply,
    ← ite_and,apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero]
  by_cases h : x=y
  · subst y
    by_cases ht : (x 3).val = k
    · have he : (S * star S) s t * (adjoint (V x) * star (adjoint (W x))) a b =
          S s t * adjoint (V x * (W x)⁻¹) a b := by rw [hs,adjoint_mul,inverse_adjoint]
      rw [← he]
      simp only [Matrix.mul_apply,Matrix.star_apply,Finset.sum_mul,Finset.mul_sum]
      simp [ht,Fintype.sum_prod_type,star_mul',mul_mul_mul_comm,ite_and]
      rw [Finset.sum_comm]
    · simp [ht,ite_and]
  · simp [h,ite_and]

theorem planeBlock_match (cut : Lattice N) (k : ℕ) (S : Op (Fin 4)) (hs : S * star S = S)
    (V W : Lattice N → SU2) (σ : Lattice N → ℂ) (e : ℂ)
    (he : ∀ x, (x 3).val = k → σ x = edging cut (mirrorCut cut) x * seamOrientation cut * e)
    (hspin : ∀ s t, -timeSign s * S (timeSpin s) t = (gammaFive * S) s t * e)
    (T : FieldOp N)
    (hT : ∀ p q, T p q = if coarseMirror p.1 = q.1 ∧ (q.1 3).val = k then
      σ q.1 * ((1 : Op (Fin 4)) p.2.1 q.2.1 *
        adjoint (V q.1 * (W q.1)⁻¹) p.2.2 q.2.2) else 0) :
    onSpin gammaFive * onSpin S * T =
      (reflectionUnit cut).val * planeBlock k S V * star (planeBlock k S W) := by
  rw [spin_mul,mul_assoc (reflectionUnit cut).val,planeBlock_pair k S hs]
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  rw [spin_left]
  have hr (M : FieldOp N) : ((reflectionUnit cut).val * M) (x,s,a) (y,t,b) =
      reflectionSign cut (x,s,a) * M (coarseMirror x,timeSpin s,a) (y,t,b) := by
    change (reflectionMatrix cut * M) _ _ = _
    simp only [Matrix.mul_apply,reflectionMatrix,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,timeComponent_apply]
    rfl
  rw [hr]
  simp only [hT,planeBlock,Matrix.of_apply,reflectionSign]
  by_cases h : coarseMirror x = y ∧ (y 3).val = k
  · simp only [if_pos h,Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [h.1,he y h.2]
    linear_combination - (edging cut (mirrorCut cut) y * seamOrientation cut *
      adjoint (V y * (W y)⁻¹) a b) * hspin s t
  · simp [h]

end
end Paper.Reflection
