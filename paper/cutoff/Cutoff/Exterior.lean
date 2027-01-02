import Cutoff.Derivative
import YM.CF.Fock.Affine

/-! # An exterior action on the same Fock space as the block transformation -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]

lemma row_take (C : Op n) (i j : n) :
    antiB (takeF i) (coupleRow C j) = C j i • (1:FC n) := by
  rw [coupleRow,antiB_sum']
  simp only [antiB_smul',antiB,mixed,smul_ite,smul_zero,sum_ite_eq,mem_univ,if_true]

lemma row_row (C : Op n) (i j : n) : antiB (coupleRow C i) (coupleRow C j) = 0 := by
  rw [coupleRow,coupleRow,antiB_sum]
  simp only [antiB_sum',antiB_smul,antiB_smul',antiB,put_put,smul_zero,sum_const_zero]

lemma row_anti (C : Op n) (g : Cᵀ = -C) (i j : n) :
    antiB (takeF i + coupleRow C i) (takeF j + coupleRow C j) = 0 := by
  have d : C j i = -C i j := congrFun (congrFun g i) j
  have h := row_take C i j
  have k := row_take C j i
  have v := row_row C i j
  rw [d,neg_smul] at h
  unfold antiB at *
  simp only [mul_add,add_mul]
  linear_combination (norm := abel) take_take i j + h + k + v

def exteriorVector (C : Op n) : (n → ℂ) →ₗ[ℂ] FC n where
  toFun x := ∑ i, x i • (takeF i + coupleRow C i)
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

lemma exterior_square {C : Op n} (g : Cᵀ = -C) (x : n → ℂ) :
    exteriorVector C x * exteriorVector C x = 0 := by
  have h : antiB (exteriorVector C x) (exteriorVector C x) = 0 := by
    change antiB (∑ i, x i • (takeF i + coupleRow C i))
      (∑ i, x i • (takeF i + coupleRow C i)) = 0
    rw [antiB_sum]
    simp only [antiB_sum',antiB_smul,antiB_smul',row_anti C g,smul_zero,sum_const_zero]
  ext i j
  exact add_self_eq_zero.mp (Matrix.ext_iff.mpr h i j)

def exteriorAction {C : Op n} (g : Cᵀ = -C) : Grass n →ₐ[ℂ] FC n :=
  ExteriorAlgebra.lift ℂ ⟨exteriorVector C,exterior_square g⟩

lemma exterior_gen {C : Op n} (g : Cᵀ = -C) (i : n) :
    exteriorAction g (gen i) = takeF i + coupleRow C i := by
  rw [exteriorAction,gen,ExteriorAlgebra.lift_ι_apply]
  simp [exteriorVector,Pi.single_apply,ite_smul,sum_add_distrib]

end Paper.CutComparison
end

/-! ## Commuting a creation or annihilation operator from right to left -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {C : Op n} (g : Cᵀ = -C)

lemma exterior_take (i j : n) :
    antiB (exteriorAction g (gen j)) (takeF i) = -C i j • (1:FC n) := by
  rw [antiB_comm,exterior_gen]
  have h := row_take C i j
  have d : C j i = -C i j := congrFun (congrFun g i) j
  rw [d] at h
  unfold antiB at *
  rw [mul_add,add_mul,add_add_add_comm,take_take,zero_add,h]

lemma exterior_put (i j : n) :
    antiB (exteriorAction g (gen j)) (coupleRow C i) = C i j • (1:FC n) := by
  rw [exterior_gen]
  have h := row_take C j i
  have k := row_row C j i
  unfold antiB at *
  rw [mul_add,add_mul,add_add_add_comm,k,add_zero,h]

lemma pass_operator (A : FC n) (c : n → ℂ)
    (h : ∀ j, antiB (exteriorAction g (gen j)) A = c j • (1:FC n)) (x : Grass n) :
    exteriorAction g x * A =
      (∑ j, c j • exteriorAction g (deriv j x)) +
        A * exteriorAction g (subst (-1 : Op n) x) := by
  induction x using grass_induction with
  | one => simp [deriv_one]
  | add _ _ hx hy =>
    simp only [map_add,add_mul,mul_add,smul_add,sum_add_distrib,hx,hy]
    abel
  | smul s _ hx =>
    simp only [map_smul,smul_mul_assoc,mul_smul_comm,hx,smul_add,Finset.smul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => smul_comm ..
  | mul x p hx =>
    have a := eq_sub_of_add_eq (h p)
    have u : subst (-1 : Op n) (gen p) = -gen p := by
      rw [subst_gen]
      simp [Matrix.one_apply,ite_smul,neg_ite]
    rw [map_mul,Matrix.mul_assoc,a,Matrix.mul_sub,mul_smul_comm,Matrix.mul_one,
      ← Matrix.mul_assoc,hx,add_mul,map_mul,u,map_mul,map_neg]
    simp only [deriv_gen,map_sub,apply_ite (exteriorAction g),map_zero,smul_sub,smul_ite,
      smul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,map_mul,sum_mul,smul_mul_assoc]
    simp only [Matrix.mul_assoc,mul_neg]
    abel

end Paper.CutComparison
end

/-! ## Annihilation off the occupied plane and creation in it kill the line -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]

lemma full_put (s : Finset n) {i : n} (g : i ∈ s) :
    acts (put i) (basisKet s) = 0 := by
  apply PiLp.ext
  intro t
  have h : t.erase i ≠ s := by
    intro d
    exact notMem_erase i t (d.symm ▸ g)
  rw [put_row]
  simp [basisKet,h]

lemma cut_create (s : Finset n) (x : Ket n) :
    create (acts (cutM s) x) * lineOp (cutM s) = 0 := by
  apply op_columns
  intro t
  rw [cutLine,act_mul,cut_oneAct,act_zero,map_smul,create_def,act_sum]
  have e : (∑ i, acts (((acts (cutM s) x).ofLp i) • put i) (basisKet s)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [act_smul,cut_apply]
    split
    · next h => rw [full_put s h,smul_zero]
    · rw [zero_smul]
  rw [e,smul_zero]

lemma plane_create {P : Op n} (h : IsStarProjection P) (x : Ket n) :
    create (acts P x) * lineOp P = 0 := by
  obtain ⟨U,s,rfl⟩ := spot_projection P h
  rw [line_twist,twist_formula U,act_mul,act_mul,← twist_create,← map_mul,cut_create,map_zero]

lemma plane_remove {P : Op n} (h : IsStarProjection P) (x : Ket n) :
    remove (acts P x) * lineOp P = remove x * lineOp P := by
  have d : star P = P := h.isSelfAdjoint
  have a : acts P (acts P x) = acts P x := by rw [← act_mul,h.isIdempotentElem]
  conv_lhs => rw [← line_quant h,← Matrix.mul_assoc,quant_ann,d,a]
  conv_rhs => rw [← line_quant h,← Matrix.mul_assoc,quant_ann,d]

end Paper.CutComparison
end

/-! ## Projection identities before evaluating an ordered word -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {P : Op n} (h : IsStarProjection P)
include h

lemma right_take (i : n) :
    (∑ j, P i j • takeF j) * lineOp P = takeF i * lineOp P := by
  have p (j : n) : star (P j i) = P i j :=
    congrFun (congrFun (show star P = P from h.isSelfAdjoint) i) j
  have u := plane_remove h (basisKet i)
  rw [remove_take,remove_def] at u
  simpa only [basis_act,p] using u

lemma right_put (i : n) :
    (∑ j, P j i • put j) * lineOp P = 0 := by
  have u := plane_create h (basisKet i)
  rw [create_def] at u
  simpa only [basis_act] using u

lemma left_take (i : n) :
    lineOp P * (∑ j, P i j • takeF j) = 0 := by
  have p (j : n) : star (P j i) = P i j :=
    congrFun (congrFun (show star P = P from h.isSelfAdjoint) i) j
  have d : star (lineOp P) = lineOp P := (line_proj h).isSelfAdjoint
  simpa only [star_mul,star_sum,star_smul,p,d,star_zero,takeF] using
    congrArg star (right_put h i)

lemma left_put (i : n) :
    lineOp P * (∑ j, P j i • put j) = lineOp P * put i := by
  have p (j : n) : star (P i j) = P j i :=
    congrFun (congrFun (show star P = P from h.isSelfAdjoint) j) i
  have d : star (lineOp P) = lineOp P := (line_proj h).isSelfAdjoint
  simpa only [star_mul,star_sum,star_smul,p,d,takeF,star_star] using
    congrArg star (right_take h i)

end Paper.CutComparison
end

/-! ## Projection of matrix elements in the two occupied states -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {P C : Op n} (h : IsStarProjection P) (e : P * C = C * Pᵀ)
    (L : FC n →ₗ[ℂ] ℂ)

lemma coupled_read :
    (fun i => L (coupleRow C i)) = C *ᵥ (fun i => L (put i)) := by
  funext i
  simp only [coupleRow,map_sum,map_smul,smul_eq_mul,mulVec,dotProduct]

include h
lemma band_right (b : ∀ A, L (A * lineOp P) = L A) :
    P *ᵥ (fun i => L (takeF i)) = (fun i => L (takeF i)) := by
  funext i
  have k := congrArg L (right_take h i)
  rw [b,b,map_sum] at k
  simpa only [map_smul,smul_eq_mul] using! k

include e in
lemma band_right_zero (b : ∀ A, L (A * lineOp P) = L A) :
    P *ᵥ (fun i => L (coupleRow C i)) = 0 := by
  have d : Pᵀ *ᵥ (fun i => L (put i)) = 0 := by
    funext i
    have k := congrArg L (right_put h i)
    rw [b,map_sum,map_zero] at k
    simpa only [map_smul,smul_eq_mul] using! k
  rw [coupled_read,mulVec_mulVec,e,← mulVec_mulVec,d,mulVec_zero]

lemma band_left_zero (b : ∀ A, L (lineOp P * A) = L A) :
    P *ᵥ (fun i => L (takeF i)) = 0 := by
  funext i
  have k := congrArg L (left_take h i)
  rw [b,map_sum,map_zero] at k
  simpa only [map_smul,smul_eq_mul] using! k

include e in
lemma band_left (b : ∀ A, L (lineOp P * A) = L A) :
    P *ᵥ (fun i => L (coupleRow C i)) = (fun i => L (coupleRow C i)) := by
  have d : Pᵀ *ᵥ (fun i => L (put i)) = (fun i => L (put i)) := by
    funext i
    have k := congrArg L (left_put h i)
    rw [b,b,map_sum] at k
    simpa only [map_smul,smul_eq_mul] using! k
  rw [coupled_read,mulVec_mulVec,e,← mulVec_mulVec,d]

end Paper.CutComparison
end
