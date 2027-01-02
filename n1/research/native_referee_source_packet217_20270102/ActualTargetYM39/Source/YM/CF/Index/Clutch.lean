import YM.CF.Index.Carrier

/-! # The clutching matrix

For a vector `x = (x₀,x₁)` in `F ⊕ F` let `P₀, P₁` be the 2 × 2 matrices `(x_c, ε x̄_c)`.
On pairs of 2 × 2 matrices put
`K x (v,w) = (v P₁ + P₀ w, -P₀* v + w P₁*)`.
For a unit vector `x` this is a unitary map, and for `g` in `SU(2)` it intertwines
`(v,w) ↦ (g v g*, w)` with `(v,w) ↦ (g v, w g*)`, up to moving `x` to `g x`. The first action is
the adjoint plus five trivial representations; the second is four copies of `F`. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat SU Join
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

/-- Two copies of the 2 × 2 matrices. The entry `(j,i)` is row `i`, column `j`. -/
abbrev Eight := Pair ⊕ Pair

/-- The quaternion with first column `x_c`. -/
def quat (c : Fin 2) (x : Vect) : Op F :=
  !![x.ofLp (c,0), -star (x.ofLp (c,1)); x.ofLp (c,1), star (x.ofLp (c,0))]
def size (c : Fin 2) (x : Vect) : ℂ := x.ofLp (c,0)*star (x.ofLp (c,0))+x.ofLp (c,1)*star (x.ofLp (c,1))
lemma quat_left (c x) : star (quat c x)*quat c x=size c x • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quat,size,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply] <;> ring
lemma quat_right (c x) : quat c x*star (quat c x)=size c x • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quat,size,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply] <;> ring
lemma size_sum {x : Vect} (h : ‖x‖=1) : size 0 x+size 1 x=1 := by
  have H := EuclideanSpace.norm_sq_eq x
  rw [h,one_pow,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at H
  have e (z : ℂ) : z*star z=((‖z‖^2:ℝ):ℂ) := by
    rw [show star z=(starRingEnd ℂ) z from rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold size; simp only [e]; rw [← Complex.ofReal_add,← Complex.ofReal_add,← Complex.ofReal_add,← H,Complex.ofReal_one]

/-- For `SU(2)` the inverse is the adjugate. -/
lemma fund_adj (g : E) : star (fund g)=!![fund g 1 1,-(fund g 0 1);-(fund g 1 0),fund g 0 0] := by
  have h : star (fund g)*fund g=1 := (fund_U g).1
  have e : fund g*(fund g).adjugate=1 := by rw [Matrix.mul_adjugate,fund_det,one_smul]
  rw [← Matrix.adjugate_fin_two]
  calc star (fund g)=star (fund g)*(fund g*(fund g).adjugate) := by rw [e,mul_one]
    _=_ := by rw [← mul_assoc,h,one_mul]
lemma quat_turn (g : E) (c) (x : Vect) : quat c (turn g x)=fund g*quat c x := by
  have h := fund_adj g
  have h0 : star (fund g 0 0)=fund g 1 1 := by simpa [Matrix.star_apply] using congr_fun (congr_fun h 0) 0
  have h1 : star (fund g 1 0)= -(fund g 0 1) := by simpa [Matrix.star_apply] using congr_fun (congr_fun h 0) 1
  have h2 : star (fund g 0 1)= -(fund g 1 0) := by simpa [Matrix.star_apply] using congr_fun (congr_fun h 1) 0
  have h3 : star (fund g 1 1)=fund g 0 0 := by simpa [Matrix.star_apply] using congr_fun (congr_fun h 1) 1
  have e (i : F) : (turn g x).ofLp (c,i)=fund g i 0*x.ofLp (c,0)+fund g i 1*x.ofLp (c,1) := by
    change (double g *ᵥ x.ofLp) (c,i)=_
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,double,Matrix.kronecker_apply]
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [quat,Matrix.mul_apply,Fin.sum_univ_two,e,star_add,star_mul,h0,h1,h2,h3] <;> simp <;> ring

/-- The clutching matrix. -/
def clutch (x : Vect) : Op Eight := Matrix.fromBlocks
  ((quat 1 x)ᵀ ⊗ₖ (1 : Op F)) ((1 : Op F) ⊗ₖ quat 0 x)
  (-((1 : Op F) ⊗ₖ star (quat 0 x))) (cc (quat 1 x) ⊗ₖ (1 : Op F))
lemma clutch_star (x : Vect) : star (clutch x)=Matrix.fromBlocks
    (cc (quat 1 x) ⊗ₖ (1 : Op F)) (-((1 : Op F) ⊗ₖ quat 0 x))
    ((1 : Op F) ⊗ₖ star (quat 0 x)) ((quat 1 x)ᵀ ⊗ₖ (1 : Op F)) := by
  have a : star (quat 1 x)ᵀ=cc (quat 1 x) := by ext i j; simp [Matrix.star_apply]
  have b : star (cc (quat 1 x))=(quat 1 x)ᵀ := by ext i j; simp [Matrix.star_apply]
  rw [Matrix.star_eq_conjTranspose,clutch,Matrix.fromBlocks_conjTranspose]
  simp only [← Matrix.star_eq_conjTranspose,star_neg,op_star_kron,star_one,star_star,a,b]
lemma quat_flip (c x) : cc (quat c x)*(quat c x)ᵀ=size c x • 1 := by
  have h := congrArg Matrix.transpose (quat_right c x)
  rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at h; exact h
lemma quat_flop (c x) : (quat c x)ᵀ*cc (quat c x)=size c x • 1 := by
  have h := congrArg Matrix.transpose (quat_left c x)
  rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at h; exact h
lemma clutch_mem {x : Vect} (h : ‖x‖=1) : clutch x ∈ unitary (Op Eight) := by
  have hs := size_sum h
  have k (c) : (size c x • (1 : Op F)) ⊗ₖ (1 : Op F)=size c x • 1 := by
    rw [Matrix.smul_kronecker,Matrix.one_kronecker_one]
  have l (c) : (1 : Op F) ⊗ₖ (size c x • (1 : Op F))=size c x • 1 := by
    rw [Matrix.kronecker_smul,Matrix.one_kronecker_one]
  have e : size 1 x • (1 : Op Pair)+size 0 x • 1=1 := by rw [← add_smul,add_comm,hs,one_smul]
  have f : size 0 x • (1 : Op Pair)+size 1 x • 1=1 := by rw [← add_smul,hs,one_smul]
  constructor <;> rw [clutch_star,clutch,Matrix.fromBlocks_multiply] <;>
    simp only [neg_mul,mul_neg,neg_neg,op_kron_mul,one_mul,mul_one,quat_flip,quat_flop,quat_left,quat_right,
      k,l,e,f,add_neg_cancel,neg_add_cancel,Matrix.fromBlocks_one]
lemma clutch_cont : Continuous clutch := by
  have h (c : Fin 2) : Continuous (quat c) := by
    have e (i : Pair) : Continuous (fun x : Vect => x.ofLp i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    apply continuous_matrix; intro i j
    fin_cases i <;> fin_cases j <;> simp only [quat] <;> simp <;> fun_prop
  have hs : Continuous (fun x : Vect => star (quat 0 x)) := continuous_star.comp (h 0)
  have hc : Continuous (fun x : Vect => cc (quat 1 x)) :=
    continuous_matrix fun i j => continuous_star.comp ((h 1).matrix_elem i j)
  refine Continuous.matrix_fromBlocks ?_ ?_ (Continuous.neg ?_) ?_ <;> apply continuous_matrix <;>
    rintro ⟨a,b⟩ ⟨c,d⟩ <;> simp only [Matrix.kronecker_apply]
  · exact ((h 1).matrix_elem c a).mul continuous_const
  · exact continuous_const.mul ((h 0).matrix_elem b d)
  · exact continuous_const.mul (hs.matrix_elem b d)
  · exact (hc.matrix_elem a c).mul continuous_const

/-- `g` acting on `v` by conjugation and trivially on `w`: the adjoint and five trivial copies. -/
def roll : E →* UNI Eight where
  toFun g := ⟨both (cc (fund g) ⊗ₖ fund g) 1,both_unitary (Matrix.kronecker_mem_unitary (ccU ⟨_,fund_U g⟩).property (fund_U g)) (unitary _).one_mem⟩
  map_one' := Subtype.ext (by simp only [fund_one,cc_one,Matrix.one_kronecker_one,both_one]; rfl)
  map_mul' g h := Subtype.ext (by
    change _=both _ _*both _ _
    rw [both_mul,op_kron_mul,← cc_mul,← fund_mul,mul_one])
/-- `g` acting by `(v,w) ↦ (g v,w g*)`: four copies of the defining representation. -/
def quad : E →* UNI Eight where
  toFun g := ⟨both ((1 : Op F) ⊗ₖ fund g) (cc (fund g) ⊗ₖ 1),both_unitary (Matrix.kronecker_mem_unitary (unitary _).one_mem (fund_U g)) (Matrix.kronecker_mem_unitary (ccU ⟨_,fund_U g⟩).property (unitary _).one_mem)⟩
  map_one' := Subtype.ext (by simp only [fund_one,cc_one,Matrix.one_kronecker_one,both_one]; rfl)
  map_mul' g h := Subtype.ext (by
    change _=both _ _*both _ _
    rw [both_mul,op_kron_mul,op_kron_mul,← cc_mul,← fund_mul,mul_one])
theorem clutch_turn (g : E) (x : Vect) : (quad g).val*clutch x=clutch (turn g x)*(roll g).val := by
  have h : star (fund g)*fund g=1 := (fund_U g).1
  have t : (fund g)ᵀ*cc (fund g)=1 := by
    have h := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul,Matrix.transpose_one] at h; exact h
  change both _ _*_=_*both _ _
  simp only [both,clutch,Matrix.fromBlocks_multiply,quat_turn,op_kron_mul,Matrix.transpose_mul,star_mul,cc_mul,
    zero_mul,mul_zero,add_zero,zero_add,mul_one,one_mul,neg_mul,mul_neg,neg_zero,mul_assoc,h,t]
end YM.CF.Index.Section
