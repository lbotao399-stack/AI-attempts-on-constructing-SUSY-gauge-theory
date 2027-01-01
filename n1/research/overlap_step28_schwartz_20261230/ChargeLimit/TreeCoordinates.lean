import ChargeLimit.AdapterGenerator

/-! Physical Lie coordinates at the identity and their exact extraction by the Pauli traces. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def gen (v : Vec) : Mat := ∑ a, (-Complex.I/2 * (v a : ℂ)) • pauli a

lemma add (v w : Vec) : gen (v+w) = gen v + gen w := by
  simp only [gen,Pi.add_apply,Complex.ofReal_add,mul_add,add_smul,Finset.sum_add_distrib]

lemma neg (v : Vec) : gen (-v) = -gen v := by
  simp only [gen,Pi.neg_apply,Complex.ofReal_neg,mul_neg,neg_smul,Finset.sum_neg_distrib]

lemma skew (v : Vec) : star (gen v) = -gen v := by
  simp only [gen,star_sum,star_smul,pauli_adjoint,Complex.star_def,map_mul,map_div₀,
    map_neg,map_ofNat,Complex.conj_I,Complex.conj_ofReal,← Finset.sum_neg_distrib]
  simp only [neg_smul,neg_div,neg_mul,neg_neg]

lemma trace_pair (a b : Fin 3) :
    trace (pauli a * pauli b) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauli,trace_fin_two]

lemma recover (a : Fin 3) (v : Vec) :
    trace (pauli a * gen v) = -Complex.I * (v a:ℂ) := by
  simp only [gen,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,trace_pair,smul_eq_mul,
    mul_ite,mul_zero]
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ a)]
  ring

theorem injective : Function.Injective gen := by
  intro v w h
  funext a
  have he := (recover a v).symm.trans ((congrArg (fun M => trace (pauli a * M)) h).trans
    (recover a w))
  exact Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) he)

end ChargeLimit.Tree
