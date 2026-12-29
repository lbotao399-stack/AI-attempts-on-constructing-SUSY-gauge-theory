--@upstream 1 5
# SU(2) and its adjoint representation

The gauge group is `SU(2)` in its defining representation. The matter field is
one left-handed Weyl field in the adjoint representation, which is the field
content of four-dimensional N = 1 supersymmetric Yang-Mills theory.

The adjoint is realized as the symmetric square of the defining representation,
in the orthonormal basis `e₀e₀, √2 e₀e₁, e₁e₁`. This form is multiplicative for
all 2 × 2 matrices, not only for group elements.

The names `F`, `Sheet`, `Slot`, `each`, `triple`, `matter` are those of the
interface used by the rest of the proof.
--@upstream 10 17
/-- Color index of the defining representation. -/
abbrev F := Fin 2
/-- Index of the adjoint representation. -/
abbrev Sheet := Fin 3
/-- One copy of the adjoint. -/
abbrev Slot := Fin 1 × Sheet

lemma slots : Fintype.card Slot = 3 := by simp [Slot,Sheet]
--@upstream 25 35
  n := 1
--@upstream 37 67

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
--@upstream 75 78
lemma each_det_pow (A : Op F) : (each A).det=A.det^3 := by
  have h := rt_sq
  rw [Matrix.det_fin_three,Matrix.det_fin_two]; simp [each]
  linear_combination (2*A 0 0*A 0 1^2*A 1 0^2*A 1 1-2*A 0 0^2*A 0 1*A 1 0*A 1 1^2)*h
lemma each_det (U : E) : (each (fund U)).det=1 := by rw [each_det_pow,fund_det,one_pow]
--@upstream 81 84
/-- Weyl matter. -/
--@upstream 86 91
  apply continuous_matrix; intro i j; fin_cases i <;> fin_cases j <;> simp [each] <;> fun_prop
--@upstream 94 97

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
