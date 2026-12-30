import Paper.WaveSpin

/-! # The Gram vertex and its squared trace in matter units -/

namespace Paper.Wave
open Matrix Complex
noncomputable section

/-- First Taylor polynomial of P₊P at zero momentum. -/
def linear (p : Fin 4 → ℝ) := ∑ i, (p i/2:ℝ) • direction i

lemma linear_shift (p : Fin 4 → ℝ) (q : ℝ) (a : Fin 4) :
    linear (p+Pi.single a (2*q))=linear p+q • direction a := by
  simp only [linear,Pi.add_apply,add_div,add_smul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same,show 2*q/2=q by ring]
  · intro i _ h
    simp [Pi.single_eq_of_ne h]
  simp

theorem vertex (p : Fin 4 → ℝ) (q : ℝ) (a : Fin 4) :
    direction 1 * star (linear p) +
      linear (p+Pi.single a (2*q)) * star (direction 1) =
      p 1 • chiral + q • (direction a * star (direction 1)) := by
  have e : direction 1 * star (linear p) + linear p * star (direction 1) = p 1 • chiral := by
    simp only [linear,star_sum,star_smul,star_trivial,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.smul_mul,Matrix.mul_smul,← Finset.sum_add_distrib,← smul_add,clifford]
    rw [Finset.sum_eq_single 1]
    · rw [if_pos rfl]
      module
    · intro i _ h
      rw [if_neg (Ne.symm h),smul_zero]
    simp
  rw [linear_shift,add_mul,smul_mul_assoc,← add_assoc,e]

theorem spin_trace (i : Fin 4) (p q : ℝ) :
    let A := p • chiral + q • (direction i * star (direction 1))
    trace (A * star A) =
      ((2*(p^2+q^2+(if i=1 then 2*p*q else 0)):ℝ) : ℂ) := by
  let B := direction i * star (direction 1)
  have c : chiral*star B=star B := by
    unfold B
    rw [star_mul,star_star,block,← mul_assoc,chiral_square]
  have b : B*chiral=B := by
    unfold B
    rw [block,commute,mul_assoc,chiral_square]
  have d : B*star B=chiral := norm_block i 1
  have e : B+star B=if i=1 then chiral+chiral else 0 := by
    unfold B
    rw [star_mul,star_star,clifford]
  change trace ((p • chiral + q • B) * star (p • chiral + q • B)) = _
  rw [star_add,star_smul,star_smul,star_trivial p,star_trivial q,chiral_star]
  have t : (p • chiral + q • B)*(p • chiral + q • star B) =
      (p^2+q^2) • chiral + (p*q) • (B+star B) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,chiral_square,c,b,d]
    module
  rw [t,e]
  split <;> simp only [trace_add,trace_smul,chiral_trace,trace_zero,
    Complex.real_smul] <;> push_cast <;> ring

theorem adjoint_trace :
    let X := Complex.I • pauli 2
    trace (ad X*ad X)= -8 := by
  intro X
  have t : trace X=0 := by simp [X,pauli,trace_fin_two]
  rw [step01.2.2.2.1 X X t t]
  have s : X*X= -1 := by
    unfold X
    rw [show pauli 2=!![(1:ℂ),0;0,-1] by rfl,smul_mul_assoc,mul_smul_comm,smul_smul,I_mul_I]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [s,trace_neg,trace_one]
  norm_num

end
end Paper.Wave
