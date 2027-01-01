import ChargeLimit.TreeCoordinates

/-! Completeness of the three real coordinates in the traceless antihermitian matrices. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

variable {X : Mat}

def coordinates (X : Mat) : Vec := fun a => (Complex.I * trace (pauli a * X)).re

lemma real_axis (h : star X = -X) (a : Fin 3) :
    (coordinates X a : ℂ) = Complex.I * trace (pauli a * X) := by
  apply Complex.conj_eq_iff_re.mp
  change star (Complex.I * trace (pauli a * X)) = _
  rw [star_mul',← trace_conjTranspose]
  change star Complex.I * trace (star (pauli a * X)) = _
  rw [Complex.star_def,Complex.conj_I,star_mul,pauli_adjoint,h,neg_mul X,trace_neg,
    trace_mul_comm X,neg_mul_neg]

lemma expansion (h : trace X = 0) :
    ∑ a, (trace (pauli a * X)/2) • pauli a = X := by
  have he : X 1 1 = -X 0 0 := by
    rw [trace_fin_two] at h
    linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli,Fin.sum_univ_three,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,he] <;>
    ring_nf <;> simp <;> ring

theorem reconstruct (h : star X = -X) (k : trace X = 0) : gen (coordinates X) = X := by
  refine Eq.trans ?_ (expansion k)
  apply Finset.sum_congr rfl
  intro a _
  rw [real_axis h]
  congr 1
  linear_combination -(trace (pauli a * X)/2) * Complex.I_mul_I

end ChargeLimit.Tree
