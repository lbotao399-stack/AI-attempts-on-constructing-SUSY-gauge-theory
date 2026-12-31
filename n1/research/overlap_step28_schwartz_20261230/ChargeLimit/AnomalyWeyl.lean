import ChargeLimit.BornBilinear

/-! The lower two components of the second current involve just
the upper chirality of the field appearing in the transformation. -/
noncomputable section
open Paper Filter Matrix
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {α β : Fin 2} {μ ν : Fin 4}

def bar (μ : Fin 4) (α β : Fin 2) : ℂ := (metric μ:ℂ) * sigma μ α β

lemma lower (μ : Fin 4) (α : Fin 2) (b : Fin 4) :
    diracGamma μ (Fin.natAdd 2 α) b =
      ∑ β, bar μ α β * if Fin.castAdd 2 β = b then 1 else 0 := by
  have hl (i j : Fin 2) : diracGamma μ (Fin.natAdd 2 i) (Fin.castAdd 2 j) = bar μ i j := by
    fin_cases μ <;> fin_cases i <;> fin_cases j
    · change Complex.I * 0 = ((-1:ℝ):ℂ) * 0
      simp
    · change Complex.I * Complex.I = ((-1:ℝ):ℂ) * 1
      simp
    · change Complex.I * Complex.I = ((-1:ℝ):ℂ) * 1
      simp
    · change Complex.I * 0 = ((-1:ℝ):ℂ) * 0
      simp
    · change Complex.I * 0 = ((-1:ℝ):ℂ) * 0
      simp
    · change Complex.I * 1 = ((-1:ℝ):ℂ) * -Complex.I
      simp
    · change Complex.I * -1 = ((-1:ℝ):ℂ) * Complex.I
      simp
    · change Complex.I * 0 = ((-1:ℝ):ℂ) * 0
      simp
    · change Complex.I * Complex.I = ((-1:ℝ):ℂ) * 1
      simp
    · change Complex.I * 0 = ((-1:ℝ):ℂ) * 0
      simp
    · change Complex.I * 0 = ((-1:ℝ):ℂ) * 0
      simp
    · change Complex.I * -Complex.I = ((-1:ℝ):ℂ) * -1
      simp
    · change 1 = ((1:ℝ):ℂ) * 1
      simp
    · change 0 = ((1:ℝ):ℂ) * 0
      simp
    · change 0 = ((1:ℝ):ℂ) * 0
      simp
    · change 1 = ((1:ℝ):ℂ) * 1
      simp
  have hr (i j : Fin 2) : diracGamma μ (Fin.natAdd 2 i) (Fin.natAdd 2 j) = 0 := by
    fin_cases μ <;> fin_cases i <;> fin_cases j <;>
      first | rfl | exact mul_zero Complex.I
  cases b using Fin.addCases (m:=2) (n:=2) with
  | left j =>
    rw [hl]
    simp [(Fin.castAdd_injective 2 2).eq_iff,mul_ite]
  | right j =>
    have hn (i : Fin 2) : Fin.castAdd 2 i ≠ Fin.natAdd 2 j := by
      fin_cases i <;> fin_cases j <;> decide
    simp only [hr,hn,if_false,mul_zero,Finset.sum_const_zero]

lemma lower_mul (μ : Fin 4) (α : Fin 2) (A : Matrix (Fin 4) (Fin 4) ℂ) (b : Fin 4) :
    (diracGamma μ * A) (Fin.natAdd 2 α) b =
      ∑ β, bar μ α β * A (Fin.castAdd 2 β) b := by
  simp only [Matrix.mul_apply,lower,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_ite,ite_mul]

lemma second (R : QuantumTheory) (μ : Fin 4) (α : Fin 2) (f : Test) :
    R.supercurrent 0 1 μ (Fin.natAdd 2 α) f =
      ∑ β, bar μ α β • varied R 1 β true f := by
  simp only [QuantumTheory.supercurrent,zero_smul,one_smul,zero_add,Matrix.mul_assoc,lower_mul,
    varied,if_true,one_mul,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm (f:=fun β i => ∑ j, ∑ b,
    (bar μ α β * (diracGamma i * diracGamma j) (Fin.castAdd 2 β) b) •
      R.field (.strength i j b) f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

end ChargeLimit.Anomaly
