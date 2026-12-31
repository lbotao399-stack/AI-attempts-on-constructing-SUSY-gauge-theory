import TargetReconstruction.Statements
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-! Actual four-coordinate finite point tuple can be put in
distinct time slices before defining its kernel. Polynomial
direction avoidance handles all equal-coordinate configurations,
not merely generic points in the fixed time coordinate. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Polynomial
open scoped BigOperators
noncomputable section

def directionPolynomial (x : Space) : ℝ[X] :=
  ∑ μ : Fin 4, C (x μ)*X^μ.val

theorem directionPolynomial_coeff (x : Space) (μ : Fin 4) :
    (directionPolynomial x).coeff μ.val=x μ := by
  rw [directionPolynomial,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single μ]
  · simp
  · intro b _ hb
    simp [show μ.val≠b.val from
      fun h=>hb (Fin.ext h.symm)]
  · simp

theorem directionPolynomial_injective : Function.Injective directionPolynomial := by
  intro x y h
  ext μ
  have he := congrArg (fun p : ℝ[X]=>p.coeff μ.val) h
  simpa only [directionPolynomial_coeff] using he

/-- For every finite injective position tuple, there exists a
real direction with distinct projected times. The direction is
(1,t,t²,t³); each pair forbids only finitely many t. -/
theorem actualDistinctDirection (n : ℕ) (x : Fin n→Space)
    (hx : Function.Injective x) :
    ∃ t : ℝ, Function.Injective (fun j : Fin n=>∑ μ : Fin 4,t^μ.val*x j μ) := by
  classical
  let bad (ij : Fin n×Fin n) : Set ℝ :=
    if ij.1=ij.2 then ∅ else
      {t | IsRoot (directionPolynomial (x ij.1)-directionPolynomial (x ij.2)) t}
  have hfinite (ij : Fin n×Fin n) : (bad ij).Finite := by
    by_cases h : ij.1=ij.2
    · simp [bad,h]
    · simp only [bad,if_neg h]
      apply Polynomial.finite_setOf_isRoot
      intro hz
      exact h (hx (directionPolynomial_injective (sub_eq_zero.mp hz)))
  obtain ⟨t,ht⟩ := (Set.finite_iUnion hfinite).exists_notMem
  refine ⟨t,?_⟩
  intro i j he
  by_contra h
  apply ht
  refine Set.mem_iUnion.2 ⟨(i,j),?_⟩
  simp only [bad,h,if_false,Set.mem_setOf_eq,Polynomial.IsRoot,Polynomial.eval_sub,
    directionPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  have he' : (∑ μ : Fin 4,x i μ*t^μ.val)=(∑ μ : Fin 4,x j μ*t^μ.val) := by
    simpa only [mul_comm] using he
  exact sub_eq_zero.mpr he'

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualDistinctDirection

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Matrix Complex
open scoped BigOperators Matrix
noncomputable section

/-- Quaternion left multiplication by the conjugate of n gives a
rotation whose time coordinate is the actual Euclidean projection
onto n. Target time is 3, so no sign ambiguity. -/
def directionMove (n y : Space) : Space :=
  WithLp.toLp 2 ![
    n 3*y 0-y 3*n 0-(n 1*y 2-n 2*y 1),
    n 3*y 1-y 3*n 1-(n 2*y 0-n 0*y 2),
    n 3*y 2-y 3*n 2-(n 0*y 1-n 1*y 0),
    n 3*y 3+n 0*y 0+n 1*y 1+n 2*y 2]

theorem actualDirectionQuaternion (n y : Space) :
    quaternion (directionMove n y)=(quaternion n)ᴴ*quaternion y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [directionMove,quaternion,Paper.pauli,Fin.sum_univ_three,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply] <;>
    (ring_nf; simp [Complex.I_sq]; ring)

theorem actualDirectionDet (n : Space)
    (hn : n 0^2+n 1^2+n 2^2+n 3^2=1) :
    Matrix.det ((quaternion n)ᴴ)=1 := by
  have hc : ((n 0:ℂ)^2+(n 1:ℂ)^2+(n 2:ℂ)^2+(n 3:ℂ)^2)=1 := by
    simpa using congrArg Complex.ofReal hn
  rw [Matrix.det_fin_two]
  simp [quaternion,Paper.pauli,Fin.sum_univ_three,Matrix.conjTranspose_apply]
  ring_nf
  simp [Complex.I_sq]
  linear_combination hc

theorem actualDirectionUnitary (n : Space)
    (hn : n 0^2+n 1^2+n 2^2+n 3^2=1) :
    (quaternion n)ᴴ∈unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hc : ((n 0:ℂ)^2+(n 1:ℂ)^2+(n 2:ℂ)^2+(n 3:ℂ)^2)=1 := by
    simpa using congrArg Complex.ofReal hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternion,Paper.pauli,Fin.sum_univ_three,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.star_eq_conjTranspose] <;>
    (ring_nf; try simp [Complex.I_sq]; try linear_combination hc)

/-- Explicit normalized polynomial direction. The first component
is 1 before normalization, so no zero-direction case. -/
theorem actualUnitDistinctDirection (m : ℕ) (x : Fin m→Space)
    (hx : Function.Injective x) :
    ∃ n : Space, (n 0^2+n 1^2+n 2^2+n 3^2=1) ∧
      Function.Injective (fun j : Fin m => directionMove n (x j) 3) := by
  obtain ⟨t,ht⟩ := actualDistinctDirection m x hx
  let r : ℝ := Real.sqrt (1+t^2+t^4+t^6)
  have hr : 0<r := Real.sqrt_pos.2 (by positivity)
  have hsq : r^2=1+t^2+t^4+t^6 := Real.sq_sqrt (by positivity)
  let n : Space := WithLp.toLp 2 ![1/r,t/r,t^2/r,t^3/r]
  refine ⟨n,?_,?_⟩
  · change (1/r)^2+(t/r)^2+(t^2/r)^2+(t^3/r)^2=1
    field_simp [hr.ne']
    linear_combination -hsq
  · intro i j he
    apply ht
    have he' : (1/r)*x i 0+(t/r)*x i 1+(t^2/r)*x i 2+(t^3/r)*x i 3 =
        (1/r)*x j 0+(t/r)*x j 1+(t^2/r)*x j 2+(t^3/r)*x j 3 := by
      change (t^3/r)*x i 3+(1/r)*x i 0+(t/r)*x i 1+(t^2/r)*x i 2 =
        (t^3/r)*x j 3+(1/r)*x j 0+(t/r)*x j 1+(t^2/r)*x j 2 at he
      linarith
    simp only [Fin.sum_univ_four]
    norm_num
    field_simp [hr.ne'] at he'
    linarith

/-- Exact existential target Spin(4) frame of any distinct tuple,
available before point kernels. No already-established full
rotation of correlators is an input here. -/
theorem actualDistinctTimeSpinFrame (m : ℕ) (x : Fin m→Space)
    (hx : Function.Injective x) :
    ∃ (A B : SL2) (y : Fin m→Space),
      A.val∈unitaryGroup (Fin 2) ℂ ∧ B.val∈unitaryGroup (Fin 2) ℂ ∧
      (∀ j,quaternion (y j)=A.val*quaternion (x j)*B.valᵀ) ∧
      Function.Injective (fun j=>y j 3) := by
  obtain ⟨n,hn,hi⟩ := actualUnitDistinctDirection m x hx
  let A : SL2 := ⟨(quaternion n)ᴴ,actualDirectionDet n hn⟩
  refine ⟨A,1,fun j=>directionMove n (x j),actualDirectionUnitary n hn,by simp,?_,hi⟩
  intro j
  simpa [A] using actualDirectionQuaternion n (x j)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualDirectionQuaternion
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualDistinctTimeSpinFrame
