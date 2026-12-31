import ChargeLimit.CubeGamma

/-! Three even Clifford products suffice. Two diagonal products
have simple joint spectrum. The third connects the two entries
of each chirality block. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
open Complex

def east : Fin 4 → ℂ := ![I,-I,I,-I]
def west : Fin 4 → ℂ := ![-I,I,I,-I]

lemma east_eq : gamma 0 * gamma 1 = diagonal east := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma,mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,east]

lemma west_eq : gamma 2 * gamma 3 = diagonal west := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma,mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,west]

lemma separate (i j : Fin 4) (h : east i = east j) (k : west i = west j) : i = j := by
  have h₁ := congrArg Complex.im h
  have h₂ := congrArg Complex.im k
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [east] at h₁; done) | norm_num [west] at h₂

lemma same_value (a : Fin 4 → ℂ) {B : Mat} (h : diagonal a * B = B * diagonal a)
    (hne : B i j ≠ 0) : a i = a j := by
  have ht := congrArg (fun M : Mat => M i j) h
  rw [diagonal_mul,mul_diagonal,mul_comm (B i j)] at ht
  exact mul_right_cancel₀ hne ht

def Central (B : Mat) := ∀ i j : Fin 4, i < j →
  gamma i * gamma j * B = B * (gamma i * gamma j)

variable {B : Mat}

lemma Central.diagonal (h : Central B) :
    B = Matrix.diagonal (fun i => B i i) := by
  ext i j
  rw [diagonal_apply]
  split
  · next e => rw [e]
  next hn =>
    by_contra hz
    apply hn
    apply separate
    · exact same_value east (by rw [← east_eq]; exact h _ _ (by decide)) hz
    exact same_value west (by rw [← west_eq]; exact h _ _ (by decide)) hz

lemma Central.blocks (h : Central B) : B 1 1 = B 0 0 ∧ B 3 3 = B 2 2 := by
  have e := h 0 2 (by decide)
  rw [h.diagonal] at e
  have tau (i j : Fin 4) (hv : (gamma 0 * gamma 2) i j = 1) : B i i = B j j := by
    have t := congrArg (fun M : Mat => M i j) e
    simpa only [mul_diagonal,diagonal_mul,hv,mul_one,one_mul] using t.symm
  constructor <;> apply tau <;> simp [gamma,mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

end ChargeLimit.Cube
