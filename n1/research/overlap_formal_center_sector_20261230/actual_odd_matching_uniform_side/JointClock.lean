import OddMinimal

/-! One normalized joint fixed vector of the first translations in
two commuting primitive finite Weyl pairs. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [DecidableEq I] in
theorem normalize_clock (x : I → ℂ) (ne : x ≠ 0) :
    ∃ c : ℂ, star (c • x) ⬝ᵥ (c • x) = 1 := by
  obtain ⟨a,b⟩ := Complex.pos_iff.mp (lt_of_le_of_ne (dotProduct_star_self_nonneg x)
    (Ne.symm (mt dotProduct_star_self_eq_zero.mp ne)))
  let r := Real.sqrt (star x ⬝ᵥ x).re
  have p : 0 < r := Real.sqrt_pos.mpr a
  have nz : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have eq : star x ⬝ᵥ x = (r:ℂ)^2 := by
    rw [← Complex.ofReal_pow,show r^2 = (star x ⬝ᵥ x).re from Real.sq_sqrt a.le]
    exact Complex.ext rfl b.symm
  refine ⟨(r:ℂ)⁻¹,?_⟩
  rw [star_smul,dotProduct_smul,smul_dotProduct,eq,smul_eq_mul,smul_eq_mul,star_inv₀,
    Complex.star_def,Complex.conj_ofReal]
  field_simp

theorem clock_joint [Nonempty I] (U S : Op I) (c : Commute S U)
    (cyc : U^(n+1) = 1) (hs : S ∈ unitary (Op I))
    (w : I → ℂ) (fixed : U *ᵥ w = w) (nw : star w ⬝ᵥ w = 1) :
    ∃ (v : I → ℂ) (z : ℂ), U *ᵥ v = v ∧ S *ᵥ v = z • v ∧ star v ⬝ᵥ v = 1 := by
  let P := ∑ j ∈ Finset.range (n+1), U^j
  have up : U * P = P := by
    have h := mul_geom_sum U (n+1)
    rw [cyc,sub_self,sub_mul,one_mul,sub_eq_zero] at h
    exact h
  have sp : S * P = P * S := by
    unfold P
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => (c.pow_right j).eq)
  have pn : P ≠ 0 := by
    have act (j : ℕ) : U ^ j *ᵥ w = w := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,fixed]
    have e : star w ⬝ᵥ (P *ᵥ w) = (n+1:ℂ) := by
      unfold P
      rw [Matrix.sum_mulVec]
      simp only [act,Finset.sum_const,Finset.card_range,dotProduct_smul,nw]
      simp
    intro p
    rw [p,Matrix.zero_mulVec,dotProduct_zero] at e
    exact (by exact_mod_cast Nat.succ_ne_zero n : (n+1:ℂ) ≠ 0) e.symm
  obtain ⟨B,d,h⟩ := normal_diag S (hs.1.trans hs.2.symm)
  let A := P * B.val
  have ex : ∃ i, A.col i ≠ 0 := by
    by_contra! g
    have z : A = 0 := by ext i j; exact congrFun (g j) i
    apply pn
    rw [← mul_one P,← B.property.2,← mul_assoc,show P*B.val = 0 from z,zero_mul]
  obtain ⟨i,hi⟩ := ex
  have u : U * A = A := by rw [show A = P * B.val from rfl,← mul_assoc,up]
  have s : S * A = A * diagonal d := by
    have z : S * B.val = B.val * diagonal d := by rw [h,mul_assoc,B.property.1,mul_one]
    unfold A
    rw [← mul_assoc,sp,mul_assoc,z,mul_assoc]
  obtain ⟨a,ha⟩ := normalize_clock (A.col i) hi
  refine ⟨a • A.col i,d i,?_,?_,ha⟩
  · rw [Matrix.mulVec_smul]
    exact congrArg (fun M : Op I => a • M.col i) u
  rw [Matrix.mulVec_smul,smul_comm (d i)]
  congr 1
  funext j
  change (S*A) j i = d i * A j i
  rw [s,mul_diagonal,mul_comm]

variable [Nonempty I]

theorem paired_seed (U V S T : Op I) (q : ℂ) (prim : IsPrimitiveRoot q (n+1))
    (hu : U ∈ unitary (Op I)) (hv : V ∈ unitary (Op I))
    (hs : S ∈ unitary (Op I)) (ht : T ∈ unitary (Op I))
    (uv : U*V = q • (V*U)) (st : S*T = q • (T*S)) (us : Commute U S) (ut : Commute U T)
    (uc : U^(n+1) = 1) (sc : S^(n+1) = 1) :
    ∃ v : I → ℂ, U *ᵥ v = v ∧ S *ᵥ v = v ∧ star v ⬝ᵥ v = 1 := by
  obtain ⟨w,fw,nw⟩ := plane_seed U V q hu hv uv uc prim
  obtain ⟨v,z,fu,fs,nv⟩ := clock_joint U S us.symm uc hs w fw nw
  have roots : z ^ (n+1) = 1 := by
    have p (k : ℕ) : S ^ k *ᵥ v = z ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' S,← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,fs,smul_smul,pow_succ]
    have a := congrArg (fun u => star v ⬝ᵥ u) (p (n+1))
    simp only [sc,Matrix.one_mulVec,dotProduct_smul,nv,smul_eq_mul,mul_one] at a
    exact a.symm
  obtain ⟨k,_,hk⟩ := prim.eq_pow_of_pow_eq_one (show z⁻¹ ^ (n+1) = 1 by rw [inv_pow,roots,inv_one])
  have ne : z ≠ 0 := fun h0 => by simp [h0] at roots
  refine ⟨T^k *ᵥ v,?_,?_,(plane_isometry _ (pow_mem ht k) _ _).trans nv⟩
  · rw [Matrix.mulVec_mulVec,(ut.pow_right k).eq,← Matrix.mulVec_mulVec,fu]
  rw [plane_orbit _ _ _ _ _ st fs,hk,inv_mul_cancel₀ ne,one_smul]

#print axioms normalize_clock
#print axioms clock_joint
#print axioms paired_seed
end Actual1655.EvenFlux
