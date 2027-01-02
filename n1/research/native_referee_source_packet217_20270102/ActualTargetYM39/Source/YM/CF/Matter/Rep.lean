import YM.CF.Matter.Det
import YM.CF.Operator.Commute
import YM.Gauge.MatrixGroup

/-!
# SU(2) and its adjoint representation

The gauge group is `SU(2)` in its defining representation. The matter field is
one left-handed Weyl field in the adjoint representation, which is the field
content of four-dimensional N = 1 supersymmetric Yang-Mills theory.

The adjoint is realized as the symmetric square of the defining representation,
in the orthonormal basis `e₀e₀, √2 e₀e₁, e₁e₁`. This form is multiplicative for
all 2 × 2 matrices, not only for group elements.

The names `F`, `Sheet`, `Slot`, `each`, `triple`, `matter` are those of the
interface used by the rest of the proof.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF
open scoped Matrix.Norms.L2Operator Topology Matrix Kronecker
attribute [local instance] opCStarAlgebra
namespace SU
/-- Color index of the defining representation. -/
abbrev F := Fin 2
/-- Index of the adjoint representation. -/
abbrev Sheet := Fin 3
/-- One copy of the adjoint. -/
abbrev Slot := Fin 1 × Sheet

lemma slots : Fintype.card Slot = 3 := by simp [Slot,Sheet]

def image : Subgroup (UNI F) where
  carrier := {U | U.val.det=1}
  one_mem' := Matrix.det_one
  mul_mem' := fun {u v} h k => by
    change ((_:Op F)*_).det = _; rw [Matrix.det_mul, show Matrix.det u.val=1 from h, show Matrix.det v.val=1 from k,mul_one]
  inv_mem' := fun {u} h => by
    change Matrix.det (star _) = 1
    rw [Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose, show Matrix.det u.val=1 from h,star_one]

def group : Gauge where
  n := 1
  imageGroup := image
  closed_imageGroup := by
    change IsClosed {U : UNI F | U.val.det=1}; exact isClosed_eq continuous_subtype_val.matrix_det continuous_const

abbrev E := group.El
def fund (U : E) : Op F := group.mat U
lemma fund_det (U : E) : (fund U).det=1 := U.property
lemma fund_U (U : E) : fund U ∈ unitary (Op F) := U.val.property
lemma fund_cont : Continuous fund := group.continuous_mat
lemma fund_mul (U V:E) : fund (U*V)=fund U*fund V := rfl
lemma fund_inv (U:E) : fund U⁻¹=star (fund U) := rfl
lemma fund_one : fund 1=1 := rfl
end SU

-- block operations shared by copies and one-generation actions
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
namespace Join
def both (A : Op n) (B : Op m) : Op (n⊕m) := Matrix.fromBlocks A 0 0 B
lemma star_both (A : Op n) (B : Op m) : star (both A B)=both (star A) (star B) := by
  simp only [Matrix.star_eq_conjTranspose,both,Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
lemma both_mul (A C : Op n) (B D : Op m) : both A B*both C D = both (A*C) (B*D) := by simp [both,Matrix.fromBlocks_multiply]
lemma both_one : both (1 : Op n) (1 : Op m) = 1 := by simp [both]
lemma both_det (A : Op n) (B : Op m) : (both A B).det=A.det*B.det := by rw [both,Matrix.det_fromBlocks_zero₁₂]
lemma both_unitary {A : Op n} {B : Op m} (h : A ∈ unitary (Op n)) (g : B ∈ unitary (Op m)) : both A B ∈ unitary _ := by
  constructor
  · rw [star_both,both_mul,show star A * A = 1 from h.1,show star B * B = 1 from g.1,both_one]
  rw [star_both,both_mul,show A * star A = 1 from h.2, show B * star B=1 from g.2,both_one]
end Join

namespace SU
open Join ExTwo

/-- `√2` as a complex number. -/
def rt : ℂ := (Real.sqrt 2 : ℝ)
lemma rt_sq : rt*rt=2 := by
  unfold rt; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma rt_star : star rt=rt := by unfold rt; exact Complex.conj_ofReal _

/-- The symmetric square of a 2 × 2 matrix. On `SU(2)` this is the adjoint. -/
def each (A : Op F) : Op Sheet := !![
  A 0 0*A 0 0, rt*(A 0 0*A 0 1), A 0 1*A 0 1;
  rt*(A 0 0*A 1 0), A 0 0*A 1 1+A 0 1*A 1 0, rt*(A 0 1*A 1 1);
  A 1 0*A 1 0, rt*(A 1 0*A 1 1), A 1 1*A 1 1]
def triple (A : Op F) : Op Slot := (1:Op (Fin 1)) ⊗ₖ each A
lemma each_one : each 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [each]
lemma triple_one : triple 1=1 := by rw [triple,each_one,Matrix.one_kronecker_one]
lemma each_star (A) : each (star A)=star (each A) := by
  have h : (starRingEnd ℂ) rt=rt := rt_star
  ext i j; fin_cases i <;> fin_cases j <;> simp [each,Matrix.star_apply,h] <;> ring
lemma each_mul (A B) : each (A*B)=each A*each B := by
  have h := rt_sq
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [each,Matrix.mul_apply,Fin.sum_univ_succ] <;> first
      | ring1
      | linear_combination (-(A 0 0*A 0 1*B 0 0*B 1 0))*h
      | linear_combination (-(A 0 0*A 0 1*B 0 1*B 1 1))*h
      | linear_combination (-(A 0 0*A 1 0*B 0 0*B 0 1+A 0 1*A 1 1*B 1 0*B 1 1))*h
      | linear_combination (-(A 1 0*A 1 1*B 0 0*B 1 0))*h
      | linear_combination (-(A 1 0*A 1 1*B 0 1*B 1 1))*h
lemma triple_star (A) : triple (star A)=star (triple A) := by simp only [triple,each_star,op_star_kron, star_one]
lemma triple_mul (A B) : triple (A*B)=triple A*triple B := by simp only [triple,each_mul,op_kron_mul,mul_one]
lemma each_mem (U : E) : each (fund U) ∈ unitary (Op Sheet) := by
  constructor <;> rw [← each_star,← each_mul, show _*_=(1:Op F) by first | exact (fund_U U).1 | exact (fund_U U).2, each_one]
lemma each_det_pow (A : Op F) : (each A).det=A.det^3 := by
  have h := rt_sq
  rw [Matrix.det_fin_three,Matrix.det_fin_two]; simp [each]
  linear_combination (2*A 0 0*A 0 1^2*A 1 0^2*A 1 1-2*A 0 0^2*A 0 1*A 1 0*A 1 1^2)*h
lemma each_det (U : E) : (each (fund U)).det=1 := by rw [each_det_pow,fund_det,one_pow]
lemma triple_mem (U : E) : triple (fund U) ∈ unitary (Op Slot) := by
  constructor <;> rw [← triple_star,← triple_mul, show _*_=(1:Op F) by first | exact (fund_U U).1 | exact (fund_U U).2, triple_one]
lemma triple_det (U : E) : (triple (fund U)).det=1 := by rw [triple,Matrix.det_kronecker,Matrix.det_one,each_det]; simp

/-- Weyl matter. -/
def matter : E →* UNI Slot where
  toFun U := ⟨triple (fund U), triple_mem U⟩
  map_mul' U V := Subtype.ext (triple_mul (fund U) (fund V))
  map_one' := Subtype.ext triple_one
@[simp] lemma matter_matrix (U : E) : (matter U).val=triple (fund U) := rfl
lemma each_cont : Continuous each := by
  apply continuous_matrix; intro i j; fin_cases i <;> fin_cases j <;> simp [each] <;> fun_prop
lemma triple_cont : Continuous triple := by
  apply continuous_matrix
  rintro ⟨x,i⟩ ⟨y,j⟩; simp only [triple,Matrix.kronecker_apply]; exact continuous_const.mul (each_cont.matrix_elem i j)
lemma matter_cont : Continuous (fun x => (matter x).val) := triple_cont.comp fund_cont

/-- Index of the auxiliary unit vector field. In the SU(5) proof this field takes
values in the defining representation and determines the pairing of the matter
fields. The pairing of the adjoint is constant, so here the gauge group acts
trivially on the auxiliary field. Its five components keep the connectivity of the
sphere that the extension arguments use. -/
abbrev Aux := Fin 5
/-- The trivial action on the auxiliary field. -/
def aux (_ : E) : Op Aux := 1
lemma aux_U (U : E) : aux U ∈ unitary (Op Aux) := (unitary _).one_mem
lemma aux_mul (U V : E) : aux (U*V)=aux U*aux V := (mul_one _).symm
lemma aux_inv (U : E) : aux U⁻¹=star (aux U) := (star_one _).symm
lemma aux_one : aux 1=1 := rfl
lemma aux_cont : Continuous aux := continuous_const
end SU
end YM.CF
