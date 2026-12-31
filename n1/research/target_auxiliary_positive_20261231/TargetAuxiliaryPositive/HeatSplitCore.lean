import TargetReconstruction.Statements.AuxiliarySplit
import TargetAuxiliaryPositive.GrassmannDeriv
import TargetAuxiliaryPositive.SeamRetiming
import TargetAuxiliaryPositive.SymmetriesSeam
import TargetAuxiliaryPositive.MassBerezinGram
import TargetAuxiliaryPositive.HeatFlow
import ActualWilsonHeatRows
import ActualMidReflection
import FineCoarseCrossing

/-!
# Core spin, mirror-derivative, half-space, and crossing-bond lemmas for `(L3) HeatSplit`
-/

namespace TargetAuxiliaryPositive
open Matrix Complex Paper Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open TargetReconstruction TargetReconstruction.Step05
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## 1. Spin-4 reflection & crossing channel identities (fast algebraic proofs) -/

section SpinIdentities

lemma mirrorSpin_eval :
    mirrorSpin = !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0] := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [mirrorSpin, chargeConj, gamma]

lemma mirrorSpin_gamma_spatial (μ : Fin 4) (hμ : μ ≠ 3) :
    mirrorSpin * (gamma μ).map star * mirrorSpin = gamma μ := by
  fin_cases μ
  · rw [mirrorSpin_eval]
    ext s t; fin_cases s <;> fin_cases t <;>
      apply Complex.ext <;>
      simp [gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · rw [mirrorSpin_eval]
    ext s t; fin_cases s <;> fin_cases t <;>
      apply Complex.ext <;>
      simp [gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · rw [mirrorSpin_eval]
    ext s t; fin_cases s <;> fin_cases t <;>
      apply Complex.ext <;>
      simp [gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · exact (hμ rfl).elim

lemma mirrorSpin_gamma_three :
    mirrorSpin * (gamma 3).map star * mirrorSpin = -gamma 3 := by
  rw [mirrorSpin_eval]
  ext s t; fin_cases s <;> fin_cases t <;>
    apply Complex.ext <;>
    simp [gamma, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

lemma mirrorSpin_minusProj_spatial (μ : Fin 4) (hμ : μ ≠ 3) :
    mirrorSpin * (minusProj μ).map star * mirrorSpin = minusProj μ := by
  have h1 : (minusProj μ).map star = (1 / 2 : ℂ) • (1 - (gamma μ).map star) := by
    ext s t; by_cases h : s = t <;> simp [minusProj, Complex.real_smul, h, map_ofNat]
  have h2 : minusProj μ = (1 / 2 : ℂ) • (1 - gamma μ) := by
    ext s t; simp [minusProj, Complex.real_smul]
  rw [h1, h2, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, mirrorSpin_sq,
    mirrorSpin_gamma_spatial μ hμ]

lemma mirrorSpin_plusProj_spatial (μ : Fin 4) (hμ : μ ≠ 3) :
    mirrorSpin * (plusProj μ).map star * mirrorSpin = plusProj μ := by
  have h1 : (plusProj μ).map star = (1 / 2 : ℂ) • (1 + (gamma μ).map star) := by
    ext s t
    by_cases h : s = t
    · simp [plusProj, Complex.real_smul, h, map_ofNat]; ring
    · simp [plusProj, Complex.real_smul, h, map_ofNat]
  have h2 : plusProj μ = (1 / 2 : ℂ) • (1 + gamma μ) := by
    ext s t; simp [plusProj, Complex.real_smul]; ring
  rw [h1, h2, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, mirrorSpin_sq,
    mirrorSpin_gamma_spatial μ hμ]

lemma mirrorSpin_minusProj_three :
    mirrorSpin * (minusProj 3).map star * mirrorSpin = plusProj 3 := by
  have h1 : (minusProj 3).map star = (1 / 2 : ℂ) • (1 - (gamma 3).map star) := by
    ext s t; by_cases h : s = t <;> simp [minusProj, Complex.real_smul, h, map_ofNat]
  have h2 : plusProj 3 = (1 / 2 : ℂ) • (1 + gamma 3) := by
    ext s t; simp [plusProj, Complex.real_smul]; ring
  rw [h1, h2, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, mirrorSpin_sq,
    mirrorSpin_gamma_three, sub_neg_eq_add]

lemma mirrorSpin_plusProj_three :
    mirrorSpin * (plusProj 3).map star * mirrorSpin = minusProj 3 := by
  have h1 : (plusProj 3).map star = (1 / 2 : ℂ) • (1 + (gamma 3).map star) := by
    ext s t
    by_cases h : s = t
    · simp [plusProj, Complex.real_smul, h, map_ofNat]; ring
    · simp [plusProj, Complex.real_smul, h, map_ofNat]
  have h2 : minusProj 3 = (1 / 2 : ℂ) • (1 - gamma 3) := by
    ext s t; simp [minusProj, Complex.real_smul]
  rw [h1, h2, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, mirrorSpin_sq,
    mirrorSpin_gamma_three, ← sub_eq_add_neg]

lemma minusProj_three_star_entry (s t : Fin 4) : star (minusProj 3 t s) = minusProj 3 s t := by
  fin_cases s <;> fin_cases t <;>
    apply Complex.ext <;> simp [minusProj, gamma]

lemma plusProj_three_star_entry (s t : Fin 4) : star (plusProj 3 t s) = plusProj 3 s t := by
  fin_cases s <;> fin_cases t <;>
    apply Complex.ext <;> simp [plusProj, gamma]

lemma minusProj_three_transpose : (minusProj 3)ᵀ = minusProj 3 := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [minusProj, gamma]

lemma plusProj_three_transpose : (plusProj 3)ᵀ = plusProj 3 := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [plusProj, gamma]

lemma charge_sq_four : chargeConj * chargeConj = -1 := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [chargeConj, Matrix.mul_apply, Fin.sum_univ_four]

lemma charge_gammaFive_comm : chargeConj * gammaFive = gammaFive * chargeConj := by
  ext s t; fin_cases s <;> fin_cases t <;>
    apply Complex.ext <;>
    simp [chargeConj, gammaFive, Matrix.mul_apply, Fin.sum_univ_four]

lemma minusProj_add_plusProj : minusProj 3 + plusProj 3 = 1 := by
  ext s t
  by_cases h : s = t
  · simp [minusProj, plusProj, Complex.real_smul, Matrix.one_apply, h]; ring
  · simp [minusProj, plusProj, Complex.real_smul, h]

lemma plusProj_sq_three : plusProj 3 * plusProj 3 = plusProj 3 := by
  conv_lhs => lhs; unfold plusProj
  rw [smul_mul_assoc, add_mul, one_mul, eig_p]
  module

lemma plusProj_charge : plusProj 3 * chargeConj = chargeConj * minusProj 3 := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [minusProj, plusProj, chargeConj, gamma, Matrix.mul_apply, Fin.sum_univ_four]

lemma minusProj_charge : minusProj 3 * chargeConj = chargeConj * plusProj 3 := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [minusProj, plusProj, chargeConj, gamma, Matrix.mul_apply, Fin.sum_univ_four]

lemma charge_minus_plus_sub : chargeConj * (minusProj 3 - plusProj 3) = mirrorSpin := by
  rw [mirrorSpin]
  have h : minusProj 3 - plusProj 3 = -gamma 3 := by
    ext s t; simp [minusProj, plusProj, Complex.real_smul]; ring
  rw [h, Matrix.mul_neg]

lemma charge_plusProj_charge : chargeConj * plusProj 3 * chargeConj = -minusProj 3 := by
  rw [Matrix.mul_assoc, plusProj_charge, ← Matrix.mul_assoc, charge_sq_four, Matrix.neg_mul,
    Matrix.one_mul]

lemma charge_minusProj_charge : chargeConj * minusProj 3 * chargeConj = -plusProj 3 := by
  rw [Matrix.mul_assoc, minusProj_charge, ← Matrix.mul_assoc, charge_sq_four, Matrix.neg_mul,
    Matrix.one_mul]

lemma charge_plusProj_transpose : (chargeConj * plusProj 3)ᵀ = -(chargeConj * minusProj 3) := by
  rw [Matrix.transpose_mul, plusProj_three_transpose, charge_skew, Matrix.mul_neg, plusProj_charge]

lemma charge_minusProj_transpose : (chargeConj * minusProj 3)ᵀ = -(chargeConj * plusProj 3) := by
  rw [Matrix.transpose_mul, minusProj_three_transpose, charge_skew, Matrix.mul_neg, minusProj_charge]

lemma mirrorSpin_mul_plusProj : mirrorSpin * plusProj 3 = -(chargeConj * plusProj 3) := by
  rw [mirrorSpin, Matrix.neg_mul, Matrix.mul_assoc, eig_p]

lemma mirrorSpin_mul_minusProj : mirrorSpin * minusProj 3 = chargeConj * minusProj 3 := by
  rw [mirrorSpin, Matrix.neg_mul, Matrix.mul_assoc, eig_m, Matrix.mul_neg, neg_neg]

/-- Spin channels for the midplane crossing (`x⁺ 3 = P - 1`, `y⁻ 3 = P`). -/
def aMid (ch : Fin 2) (k : Fin 4) (α : Fin 4) : ℂ :=
  if ch = 0 then ((1 / 2 : ℂ) • (plusProj 3 * chargeConj)) α k
  else ((1 / 2 : ℂ) • minusProj 3) α k

def bMid (ch : Fin 2) (k : Fin 4) (α : Fin 4) : ℂ :=
  if ch = 0 then minusProj 3 α k else 0

/-- Spin channels for the wrap crossing (`y⁻ 3 = 2P - 1`, `x⁺ 3 = 0`). -/
def aWrap (ch : Fin 2) (k : Fin 4) (α : Fin 4) : ℂ :=
  if ch = 0 then ((1 / 2 : ℂ) • (minusProj 3 * chargeConj)) α k
  else ((1 / 2 : ℂ) • plusProj 3) α k

def bWrap (ch : Fin 2) (k : Fin 4) (α : Fin 4) : ℂ :=
  if ch = 0 then plusProj 3 α k else 0

lemma aMid_real (ch : Fin 2) (k α : Fin 4) : star (aMid ch k α) = aMid ch k α := by
  fin_cases ch <;> fin_cases k <;> fin_cases α <;>
    simp [aMid, plusProj, minusProj, chargeConj, gamma, Matrix.mul_apply, Fin.sum_univ_four]

lemma bMid_real (ch : Fin 2) (k α : Fin 4) : star (bMid ch k α) = bMid ch k α := by
  fin_cases ch <;> fin_cases k <;> fin_cases α <;>
    simp [bMid, minusProj, gamma]

lemma aWrap_real (ch : Fin 2) (k α : Fin 4) : star (aWrap ch k α) = aWrap ch k α := by
  fin_cases ch <;> fin_cases k <;> fin_cases α <;>
    simp [aWrap, plusProj, minusProj, chargeConj, gamma, Matrix.mul_apply, Fin.sum_univ_four]

lemma bWrap_real (ch : Fin 2) (k α : Fin 4) : star (bWrap ch k α) = bWrap ch k α := by
  fin_cases ch <;> fin_cases k <;> fin_cases α <;>
    simp [bWrap, plusProj, gamma]

private lemma spin_sum_eq_mul_transpose (A B : Matrix (Fin 4) (Fin 4) ℂ) (γ β : Fin 4) :
    (∑ k : Fin 4, (∑ α : Fin 4, mirrorSpin γ α * A α k) * B β k) =
      (mirrorSpin * A * Bᵀ) γ β := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.mul_apply, Matrix.transpose_apply]

lemma mid_aa (γ β : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, (∑ α : Fin 4, mirrorSpin γ α * aMid ch k α) * aMid ch k β =
      (1 / 4 : ℂ) * mirrorSpin γ β := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [aMid, ↓reduceIte, h10]
  rw [spin_sum_eq_mul_transpose, spin_sum_eq_mul_transpose]
  have h1 : mirrorSpin * ((1 / 2 : ℂ) • (plusProj 3 * chargeConj)) *
      ((1 / 2 : ℂ) • (plusProj 3 * chargeConj))ᵀ = (1 / 4 : ℂ) • (mirrorSpin * plusProj 3) := by
    rw [Matrix.transpose_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
      Matrix.transpose_mul, charge_skew, plusProj_three_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc chargeConj,
      charge_sq_four, Matrix.neg_mul, Matrix.one_mul, neg_neg, ← Matrix.mul_assoc,
      Matrix.mul_assoc mirrorSpin, plusProj_sq_three]
    norm_num
  have h2 : mirrorSpin * ((1 / 2 : ℂ) • minusProj 3) * ((1 / 2 : ℂ) • minusProj 3)ᵀ =
      (1 / 4 : ℂ) • (mirrorSpin * minusProj 3) := by
    rw [Matrix.transpose_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
      minusProj_three_transpose, Matrix.mul_assoc, minusProj_sq]
    norm_num
  rw [h1, h2, ← Matrix.add_apply, ← smul_add, ← Matrix.mul_add, add_comm (plusProj 3),
    minusProj_add_plusProj, Matrix.mul_one]
  simp

lemma mid_ab (γ β : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, (∑ α : Fin 4, mirrorSpin γ α * aMid ch k α) * bMid ch k β =
      (1 / 2 : ℂ) * minusProj 3 γ β := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [aMid, bMid, ↓reduceIte, h10, mul_zero, Finset.sum_const_zero, add_zero]
  rw [spin_sum_eq_mul_transpose]
  have h : mirrorSpin * ((1 / 2 : ℂ) • (plusProj 3 * chargeConj)) * (minusProj 3)ᵀ =
      (1 / 2 : ℂ) • minusProj 3 := by
    rw [mul_smul_comm, smul_mul_assoc, minusProj_three_transpose, ← Matrix.mul_assoc,
      mirrorSpin_mul_plusProj, Matrix.neg_mul, charge_plusProj_charge,
      Matrix.neg_mul, Matrix.neg_mul, neg_neg, minusProj_sq]
  rw [h]; simp

lemma mid_ba (β γ : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, aMid ch k β * (∑ α : Fin 4, mirrorSpin γ α * bMid ch k α) =
      (1 / 2 : ℂ) * plusProj 3 β γ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [aMid, bMid, ↓reduceIte, h10, mul_zero, Finset.sum_const_zero, add_zero]
  have hcomm : (∑ k : Fin 4, ((1 / 2 : ℂ) • (plusProj 3 * chargeConj)) β k *
      ∑ α : Fin 4, mirrorSpin γ α * minusProj 3 α k) =
      (mirrorSpin * minusProj 3 * ((1 / 2 : ℂ) • (plusProj 3 * chargeConj))ᵀ) γ β := by
    rw [← spin_sum_eq_mul_transpose]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hcomm]
  have h : mirrorSpin * minusProj 3 * ((1 / 2 : ℂ) • (plusProj 3 * chargeConj))ᵀ =
      (1 / 2 : ℂ) • plusProj 3 := by
    rw [Matrix.transpose_smul, mul_smul_comm, mirrorSpin_mul_minusProj, Matrix.transpose_mul,
      charge_skew, plusProj_three_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc (minusProj 3), minusProj_charge, Matrix.mul_neg,
      Matrix.mul_assoc chargeConj (plusProj 3), plusProj_sq_three,
      ← Matrix.mul_assoc chargeConj chargeConj, charge_sq_four, Matrix.neg_mul, Matrix.one_mul,
      neg_neg]
  rw [h, Matrix.smul_apply, smul_eq_mul]
  have ht := congrFun (congrFun plusProj_three_transpose β) γ
  simpa using congrArg ((1 / 2 : ℂ) * ·) ht

lemma mid_bb (γ β : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, (∑ α : Fin 4, mirrorSpin γ α * bMid ch k α) * bMid ch k β =
      (chargeConj * minusProj 3) γ β := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [bMid, ↓reduceIte, h10, mul_zero, Finset.sum_const_zero, add_zero]
  rw [spin_sum_eq_mul_transpose, minusProj_three_transpose, Matrix.mul_assoc, minusProj_sq,
    mirrorSpin_mul_minusProj]

lemma wrap_aa (γ β : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, (∑ α : Fin 4, mirrorSpin γ α * aWrap ch k α) * aWrap ch k β =
      (1 / 4 : ℂ) * mirrorSpin γ β := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [aWrap, ↓reduceIte, h10]
  rw [spin_sum_eq_mul_transpose, spin_sum_eq_mul_transpose]
  have h1 : mirrorSpin * ((1 / 2 : ℂ) • (minusProj 3 * chargeConj)) *
      ((1 / 2 : ℂ) • (minusProj 3 * chargeConj))ᵀ = (1 / 4 : ℂ) • (mirrorSpin * minusProj 3) := by
    rw [Matrix.transpose_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
      Matrix.transpose_mul, charge_skew, minusProj_three_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc chargeConj,
      charge_sq_four, Matrix.neg_mul, Matrix.one_mul, neg_neg, ← Matrix.mul_assoc,
      Matrix.mul_assoc mirrorSpin, minusProj_sq]
    norm_num
  have h2 : mirrorSpin * ((1 / 2 : ℂ) • plusProj 3) * ((1 / 2 : ℂ) • plusProj 3)ᵀ =
      (1 / 4 : ℂ) • (mirrorSpin * plusProj 3) := by
    rw [Matrix.transpose_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
      plusProj_three_transpose, Matrix.mul_assoc, plusProj_sq_three]
    norm_num
  rw [h1, h2, ← Matrix.add_apply, ← smul_add, ← Matrix.mul_add, minusProj_add_plusProj,
    Matrix.mul_one]
  simp

lemma wrap_ab (γ β : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, (∑ α : Fin 4, mirrorSpin γ α * aWrap ch k α) * bWrap ch k β =
      -(1 / 2 : ℂ) * plusProj 3 γ β := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [aWrap, bWrap, ↓reduceIte, h10, mul_zero, Finset.sum_const_zero, add_zero]
  rw [spin_sum_eq_mul_transpose]
  have h : mirrorSpin * ((1 / 2 : ℂ) • (minusProj 3 * chargeConj)) * (plusProj 3)ᵀ =
      (-(1 / 2 : ℂ)) • plusProj 3 := by
    rw [mul_smul_comm, smul_mul_assoc, plusProj_three_transpose, ← Matrix.mul_assoc,
      mirrorSpin_mul_minusProj, charge_minusProj_charge, Matrix.neg_mul,
      plusProj_sq_three, smul_neg, ← neg_smul]
  rw [h]; simp

lemma wrap_ba (β γ : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, aWrap ch k β * (∑ α : Fin 4, mirrorSpin γ α * bWrap ch k α) =
      -(1 / 2 : ℂ) * minusProj 3 β γ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [aWrap, bWrap, ↓reduceIte, h10, mul_zero, Finset.sum_const_zero, add_zero]
  have hcomm : (∑ k : Fin 4, ((1 / 2 : ℂ) • (minusProj 3 * chargeConj)) β k *
      ∑ α : Fin 4, mirrorSpin γ α * plusProj 3 α k) =
      (mirrorSpin * plusProj 3 * ((1 / 2 : ℂ) • (minusProj 3 * chargeConj))ᵀ) γ β := by
    rw [← spin_sum_eq_mul_transpose]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hcomm]
  have h : mirrorSpin * plusProj 3 * ((1 / 2 : ℂ) • (minusProj 3 * chargeConj))ᵀ =
      (-(1 / 2 : ℂ)) • minusProj 3 := by
    rw [Matrix.transpose_smul, mul_smul_comm, mirrorSpin_mul_plusProj, Matrix.transpose_mul,
      charge_skew, minusProj_three_transpose, Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      charge_plusProj_charge, Matrix.neg_mul, minusProj_sq, smul_neg, ← neg_smul]
  rw [h, Matrix.smul_apply, smul_eq_mul]
  have ht := congrFun (congrFun minusProj_three_transpose β) γ
  simpa using congrArg ((-(1 / 2 : ℂ)) * ·) ht

lemma wrap_bb (γ β : Fin 4) :
    ∑ ch : Fin 2, ∑ k : Fin 4, (∑ α : Fin 4, mirrorSpin γ α * bWrap ch k α) * bWrap ch k β =
      -(chargeConj * plusProj 3) γ β := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp only [bWrap, ↓reduceIte, h10, mul_zero, Finset.sum_const_zero, add_zero]
  rw [spin_sum_eq_mul_transpose, plusProj_three_transpose, Matrix.mul_assoc, plusProj_sq_three,
    mirrorSpin_mul_plusProj, Matrix.neg_apply]

end SpinIdentities

/-! ## 2. Mirror matrix and Grassmann derivative identities -/

section MirrorGrassDeriv

variable {N : ℕ+}

def mirrorMat (N : ℕ+) : FieldOp N :=
  Matrix.of fun p q =>
    if q.1 = mirrorGluinoSite p.1 ∧ q.2.2 = p.2.2 then mirrorSpin q.2.1 p.2.1 else 0

lemma mirrorMat_transpose : (mirrorMat N)ᵀ = mirrorMat N := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩
  simp only [Matrix.transpose_apply, mirrorMat, Matrix.of_apply]
  have hiff : (x = mirrorGluinoSite y ∧ a = b) ↔ (y = mirrorGluinoSite x ∧ b = a) := by
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨(mirrorGluinoSite_involutive y).symm, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨(mirrorGluinoSite_involutive x).symm, rfl⟩
  by_cases h : y = mirrorGluinoSite x ∧ b = a
  · rw [if_pos (hiff.mpr h), if_pos h]
    have ht := congrFun (congrFun mirrorSpin_transpose β) α
    simpa using ht
  · rw [if_neg (mt hiff.mp h), if_neg h]

lemma mirrorMat_map_star : (mirrorMat N).map star = mirrorMat N := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩
  simp only [Matrix.map_apply, mirrorMat, Matrix.of_apply]
  split_ifs
  · exact mirrorSpin_real_entries β α
  · simp

lemma mirrorMat_star : star (mirrorMat N) = mirrorMat N := by
  ext p q
  rw [Matrix.star_apply]
  have htr : mirrorMat N q p = mirrorMat N p q := by
    have := congrFun (congrFun (mirrorMat_transpose (N := N)) p) q
    simpa using this
  rw [htr]
  have := congrFun (congrFun (mirrorMat_map_star (N := N)) p) q
  simpa using this

lemma mirrorMat_sq : mirrorMat N * mirrorMat N = 1 := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (mirrorGluinoSite x)]
  · rw [Fintype.sum_prod_type]
    have hsum : ∀ γ : Fin 4,
        (∑ c : Fin 3, mirrorMat N (x, α, a) (mirrorGluinoSite x, γ, c) *
          mirrorMat N (mirrorGluinoSite x, γ, c) (y, β, b)) =
        if y = x ∧ b = a then mirrorSpin β γ * mirrorSpin γ α else 0 := by
      intro γ
      rw [Finset.sum_eq_single a]
      · simp only [mirrorMat, Matrix.of_apply, true_and, ↓reduceIte, mirrorGluinoSite_involutive]
        by_cases h : y = x ∧ b = a
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h, mul_zero]
      · intro c _ hc; simp [mirrorMat, hc]
      · simp
    simp_rw [hsum]
    by_cases h : y = x ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      have hsq := congrFun (congrFun mirrorSpin_sq β) α
      simp only [Matrix.mul_apply, Matrix.one_apply] at hsq
      simpa [eq_comm] using hsq
    · simp only [if_neg h, Finset.sum_const_zero, Matrix.one_apply]
      rw [if_neg]
      intro heq
      apply h
      cases heq
      exact ⟨rfl, rfl⟩
  · intro z _ hz
    apply Finset.sum_eq_zero; intro ⟨γ, c⟩ _
    simp [mirrorMat, hz]
  · simp

lemma mirrorMat_mul_onSpin (A : Matrix (Fin 4) (Fin 4) ℂ) :
    mirrorMat N * onSpin (N := N) A * mirrorMat N = onSpin (N := N) (mirrorSpin * A * mirrorSpin) := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩
  have hL : ∀ q : Component N, (mirrorMat N * onSpin (N := N) A) (x, α, a) q =
      if q.1 = mirrorGluinoSite x ∧ q.2.2 = a then
        (mirrorSpin * A) α q.2.1 else 0 := by
    rintro ⟨z, γ, c⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (mirrorGluinoSite x)]
    · rw [Fintype.sum_prod_type]
      have h1 : ∀ δ : Fin 4,
          (∑ d : Fin 3, mirrorMat N (x, α, a) (mirrorGluinoSite x, δ, d) *
            onSpin (N := N) A (mirrorGluinoSite x, δ, d) (z, γ, c)) =
          if z = mirrorGluinoSite x ∧ c = a then mirrorSpin α δ * A δ γ else 0 := by
        intro δ
        rw [Finset.sum_eq_single a]
        · by_cases h : z = mirrorGluinoSite x ∧ c = a
          · obtain ⟨rfl, rfl⟩ := h
            simp only [mirrorMat, onSpin, Matrix.of_apply, and_self, ↓reduceIte,
              Matrix.one_apply_eq, mul_one]
            have ht := congrFun (congrFun mirrorSpin_transpose α) δ
            simpa using congrArg (· * A δ γ) ht
          · simp only [mirrorMat, onSpin, Matrix.of_apply, if_neg h, and_self, ↓reduceIte]
            by_cases hz : mirrorGluinoSite x = z
            · have hc : a ≠ c := fun hac => h ⟨hz.symm, hac.symm⟩
              simp [hz, hc]
            · simp [hz]
        · intro d _ hd; simp [mirrorMat, hd]
        · simp
      simp_rw [h1]
      by_cases h : z = mirrorGluinoSite x ∧ c = a
      · simp only [if_pos h, Matrix.mul_apply]
      · simp [h]
    · intro z' _ hz'
      apply Finset.sum_eq_zero; intro ⟨δ, d⟩ _
      simp [mirrorMat, hz']
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (mirrorGluinoSite x)]
  · rw [Fintype.sum_prod_type]
    have h2 : ∀ γ : Fin 4,
        (∑ c : Fin 3, (mirrorMat N * onSpin (N := N) A) (x, α, a) (mirrorGluinoSite x, γ, c) *
          mirrorMat N (mirrorGluinoSite x, γ, c) (y, β, b)) =
        if y = x ∧ b = a then (mirrorSpin * A) α γ * mirrorSpin γ β else 0 := by
      intro γ
      rw [Finset.sum_eq_single a]
      · rw [hL]
        simp only [mirrorMat, Matrix.of_apply, and_self, ↓reduceIte, mirrorGluinoSite_involutive]
        by_cases h : y = x ∧ b = a
        · rw [if_pos h, if_pos h]
          have ht := congrFun (congrFun mirrorSpin_transpose γ) β
          simpa using congrArg ((mirrorSpin * A) α γ * ·) ht
        · rw [if_neg h, if_neg h, mul_zero]
      · intro c _ hc; rw [hL]; simp [hc]
      · simp
    simp_rw [h2]
    by_cases h : y = x ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [onSpin, Matrix.mul_apply]
    · simp only [if_neg h, Finset.sum_const_zero, onSpin, Matrix.of_apply]
      by_cases hxy : x = y
      · have hab : a ≠ b := fun hab => h ⟨hxy.symm, hab.symm⟩
        simp [hxy, hab]
      · simp [hxy]
  · intro z _ hz
    apply Finset.sum_eq_zero; intro ⟨γ, c⟩ _
    rw [hL]; simp [hz]
  · simp

lemma mirrorMat_charge :
    mirrorMat N * onSpin (N := N) chargeConj * mirrorMat N = -onSpin (N := N) chargeConj := by
  rw [mirrorMat_mul_onSpin, mirrorSpin_charge, spin_neg]

lemma mirror_gen {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ) (p : Component N) :
    θ (gen p) = ∑ q : Component N, mirrorMat N p q • gen q := by
  rcases p with ⟨x, α, a⟩
  change θ (gluino (x, α, a)) = _
  rw [hθ.gluino, Fintype.sum_prod_type, Finset.sum_eq_single (mirrorGluinoSite x)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro β _
    rw [Finset.sum_eq_single a]
    · simp only [mirrorMat, Matrix.of_apply, and_self, ↓reduceIte, mirrorSpin, Matrix.neg_apply,
        neg_smul]
      rfl
    · intro b _ hb; simp [mirrorMat, hb]
    · simp
  · intro y _ hy
    apply Finset.sum_eq_zero; intro ⟨β, b⟩ _
    simp [mirrorMat, hy]
  · simp

lemma grassDeriv_grassParity {n : Type} [DecidableEq n] (p : n) (x : Grass n) :
    grassDeriv p (grassParity x) = -grassParity (grassDeriv p x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, grassDeriv_algebraMap, map_zero, neg_zero]
  | ι v =>
    rw [grassParity_ι, map_neg, grassDeriv_ι, AlgHom.commutes]
  | mul a b ha hb =>
    rw [map_mul, grassDeriv_mul, grassDeriv_mul, map_add, map_mul, map_mul,
      grassParity_involutive, ha, hb]
    noncomm_ring
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]

lemma grassParity_grassDeriv {n : Type} [DecidableEq n] (p : n) (x : Grass n) :
    grassParity (grassDeriv p x) = -grassDeriv p (grassParity x) := by
  rw [grassDeriv_grassParity, neg_neg]

lemma grassDeriv_ofParity {n : Type} [DecidableEq n] (p : n) {s : ℤˣ} {x : Grass n}
    (hx : OfParity s x) : OfParity (-s) (grassDeriv p x) := by
  unfold OfParity at hx ⊢
  rw [involute_eq_grassParity, grassParity_grassDeriv, ← involute_eq_grassParity, hx, map_smul,
    ← neg_smul]
  simp

lemma gen_mul_ofParity {n : Type} [DecidableEq n] (p : n) {s : ℤˣ} {x : Grass n}
    (hx : OfParity s x) : OfParity (-s) (gen p * x) := by
  have hg : OfParity (-1) (gen p) := by
    unfold OfParity; rw [involute_gen]; simp
  simpa using ofParity_mul hg hx

lemma grassDeriv_mem_halfSites (p : Component N) {x : Grassmann N} (hx : x ∈ halfSites N) :
    grassDeriv p x ∈ halfSites N := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro g ⟨z, α, a, hz, rfl⟩
    change grassDeriv p (gen (z, α, a)) ∈ halfSites N
    rw [grassDeriv_gen]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro r
    rw [grassDeriv_algebraMap]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a b ha _ hda hdb
    rw [grassDeriv_mul]
    exact add_mem (mul_mem (grassParity_mem_halfSites ha) hdb) (mul_mem hda ‹b ∈ halfSites N›)

lemma grassDeriv_eq_zero_of_not_half {p : Component N} (hp : ¬ isHalfSite p.1)
    {x : Grassmann N} (hx : x ∈ halfSites N) : grassDeriv p x = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro g ⟨z, α, a, hz, rfl⟩
    change grassDeriv p (gen (z, α, a)) = 0
    rw [grassDeriv_gen, if_neg]
    intro h
    apply hp
    have : z = p.1 := congrArg Prod.fst h
    exact this ▸ hz
  · intro r; exact grassDeriv_algebraMap p r
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro a b _ _ ha hb; rw [grassDeriv_mul, ha, hb, mul_zero, zero_mul, add_zero]

lemma grassDeriv_mirror_eq_zero_of_half (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {p : Component N} (hp : isHalfSite p.1) {x : Grassmann N} (hx : x ∈ halfSites N) :
    grassDeriv p (θ x) = 0 := by
  have hmem : θ x ∈ Algebra.adjoin ℂ
      {g : Grassmann N | ∃ z α a, ¬ isHalfSite z ∧ g = gluino (z, α, a)} := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro g ⟨z, α, a, hz, rfl⟩
      rw [hθ.gluino]
      refine Subalgebra.sum_mem _ fun β _ => Subalgebra.smul_mem _ ?_ _
      refine Algebra.subset_adjoin ⟨mirrorGluinoSite z, β, a, ?_, rfl⟩
      rw [isHalfSite_mirror_iff P hP hN]
      exact not_not.mpr hz
    · intro r
      rw [Algebra.algebraMap_eq_smul_one, hθ.smul, hθ.one]
      exact Subalgebra.smul_mem _ (one_mem _) _
    · intro a b _ _ ha hb; rw [hθ.add]; exact add_mem ha hb
    · intro a b _ _ ha hb; rw [hθ.mul]; exact mul_mem hb ha
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro g ⟨z, α, a, hz, rfl⟩
    change grassDeriv p (gen (z, α, a)) = 0
    rw [grassDeriv_gen, if_neg]
    intro h
    apply hz
    have : z = p.1 := congrArg Prod.fst h
    exact this ▸ hp
  · intro r; exact grassDeriv_algebraMap p r
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro a b _ _ ha hb; rw [grassDeriv_mul, ha, hb, mul_zero, zero_mul, add_zero]

lemma mirror_neg {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ) (x : Grassmann N) :
    θ (-x) = -θ x := by
  have h := hθ.smul (-1) x
  simpa using h

lemma mirror_grassDeriv {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    (p : Component N) (x : Grassmann N) :
    θ (grassDeriv p x) =
      -∑ q : Component N, mirrorMat N p q • grassDeriv q (θ (grassParity x)) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    have h0 : θ 0 = 0 := by simpa using hθ.smul 0 0
    rw [grassDeriv_algebraMap, h0, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      hθ.smul, hθ.one]
    simp [grassDeriv_one]
  | ι v =>
    have hv : v = ∑ r : Component N, v r • (Pi.single r 1 : Component N → ℂ) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, mirror_sum_finset hθ]
    simp only [map_smul, grassParity_ι]
    have hL : (∑ r : Component N, θ (v r • grassDeriv p (ExteriorAlgebra.ι ℂ (Pi.single r 1)))) =
        conj (v p) • (1 : Grassmann N) := by
      rw [Finset.sum_eq_single p]
      · change θ (v p • grassDeriv p (gen p)) = _
        rw [grassDeriv_gen, if_pos rfl, hθ.smul, hθ.one]
      · intro r _ hr
        change θ (v r • grassDeriv p (gen r)) = 0
        rw [grassDeriv_gen, if_neg hr, smul_zero]
        simpa using hθ.smul 0 0
      · simp
    rw [hL]
    have hθv : θ (∑ r : Component N, v r • -(ExteriorAlgebra.ι ℂ (Pi.single r (1 : ℂ)))) =
        ∑ r : Component N, (-conj (v r)) • ∑ s : Component N, mirrorMat N r s • gen s := by
      rw [mirror_sum_finset hθ]
      apply Finset.sum_congr rfl; intro r _
      have hneg : v r • -(ExteriorAlgebra.ι ℂ (Pi.single r (1 : ℂ))) = (-v r) • gen r := by
        rw [smul_neg, neg_smul]; rfl
      rw [hneg, hθ.smul, map_neg, mirror_gen hθ]
    rw [hθv]
    have hdq : ∀ q : Component N,
        grassDeriv q (∑ r : Component N, (-conj (v r)) • ∑ s : Component N, mirrorMat N r s • gen s) =
        (∑ r : Component N, -conj (v r) * mirrorMat N r q) • (1 : Grassmann N) := by
      intro q
      rw [map_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro r _
      rw [map_smul, map_sum, Finset.sum_eq_single q]
      · rw [map_smul, grassDeriv_gen, if_pos rfl, smul_smul]
      · intro s _ hs; rw [map_smul, grassDeriv_gen, if_neg hs, smul_zero]
      · simp
    have hR : (∑ q : Component N, mirrorMat N p q •
        grassDeriv q (∑ r : Component N, (-conj (v r)) • ∑ s : Component N, mirrorMat N r s • gen s)) =
        -(conj (v p) • (1 : Grassmann N)) := by
      simp_rw [hdq, smul_smul, Finset.mul_sum, Finset.sum_smul]
      rw [Finset.sum_comm, Finset.sum_eq_single p]
      · rw [← Finset.sum_smul]
        have hcoef : (∑ q : Component N, mirrorMat N p q * (-conj (v p) * mirrorMat N p q)) =
            -conj (v p) := by
          have h1 : (∑ q : Component N, mirrorMat N p q * (-conj (v p) * mirrorMat N p q)) =
              -conj (v p) * ∑ q : Component N, mirrorMat N p q * mirrorMat N q p := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            have htr : mirrorMat N q p = mirrorMat N p q := by
              have := congrFun (congrFun (mirrorMat_transpose (N := N)) p) q
              simpa using this
            rw [htr]; ring
          rw [h1]
          have hsq : (∑ q : Component N, mirrorMat N p q * mirrorMat N q p) = 1 := by
            have := congrFun (congrFun (mirrorMat_sq (N := N)) p) p
            simpa [Matrix.mul_apply] using this
          rw [hsq, mul_one]
        rw [hcoef, neg_smul]
      · intro r _ hr
        rw [← Finset.sum_smul]
        have hcoef : (∑ q : Component N, mirrorMat N p q * (-conj (v r) * mirrorMat N r q)) = 0 := by
          have h1 : (∑ q : Component N, mirrorMat N p q * (-conj (v r) * mirrorMat N r q)) =
              -conj (v r) * ∑ q : Component N, mirrorMat N p q * mirrorMat N q r := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            have htr : mirrorMat N q r = mirrorMat N r q := by
              have := congrFun (congrFun (mirrorMat_transpose (N := N)) r) q
              simpa using this
            rw [htr]; ring
          rw [h1]
          have hsq : (∑ q : Component N, mirrorMat N p q * mirrorMat N q r) = 0 := by
            have := congrFun (congrFun (mirrorMat_sq (N := N)) p) r
            simpa [Matrix.mul_apply, Matrix.one_apply, Ne.symm hr] using this
          rw [hsq, mul_zero]
        rw [hcoef, zero_smul]
      · simp
    rw [hR, neg_neg]
  | mul a b ha hb =>
    rw [grassDeriv_mul, hθ.add, hθ.mul, hθ.mul, ha, hb, map_mul, hθ.mul]
    simp only [grassDeriv_mul, mirror_grassParity hθ, grassParity_involutive, smul_add,
      Finset.sum_add_distrib, neg_add, Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul,
      mul_smul_comm, smul_mul_assoc]
    abel
  | add a b ha hb =>
    rw [map_add, hθ.add, ha, hb, map_add, hθ.add]
    simp_rw [map_add, smul_add, Finset.sum_add_distrib, neg_add]

lemma mirror_gen_mul_grassDeriv {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    (p q : Component N) (x : Grassmann N) :
    θ (gen p * grassDeriv q x) =
      ∑ a : Component N, ∑ b : Component N,
        (mirrorMat N p a * mirrorMat N q b) • (gen a * grassDeriv b (θ x)) := by
  have hpar : ∀ (s : ℤˣ) (y : Grassmann N), OfParity s y →
      θ (gen p * grassDeriv q y) =
        ∑ a : Component N, ∑ b : Component N,
          (mirrorMat N p a * mirrorMat N q b) • (gen a * grassDeriv b (θ y)) := by
    intro s y hy
    rw [hθ.mul]
    have hθg : OfParity (-1) (θ (gen p)) :=
      mirror_ofParity hθ (by unfold OfParity; rw [involute_gen]; simp)
    have hθd : OfParity (-s) (θ (grassDeriv q y)) :=
      mirror_ofParity hθ (grassDeriv_ofParity q hy)
    rw [ofParity_mul_comm hθd hθg, mirror_gen hθ, mirror_grassDeriv hθ]
    have hgy : grassParity y = ((s : ℤ) : ℂ) • y := by
      rw [← involute_eq_grassParity, hy]
    rw [hgy, hθ.smul]
    simp only [map_smul, smul_neg, Finset.mul_sum, Finset.sum_mul, mul_neg,
      mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [← neg_smul]
    congr 1
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> ring
  have hsum := evenPart_add_oddPart x
  rw [← hsum, map_add, mul_add, hθ.add, hθ.add]
  rw [hpar 1 (evenPart x) (ofParity_evenPart x), hpar (-1) (oddPart x) (ofParity_oddPart x)]
  simp_rw [map_add, mul_add, smul_add, Finset.sum_add_distrib]

lemma mirror_grassDeriv_grassDeriv {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    (p q : Component N) (x : Grassmann N) :
    θ (grassDeriv p (grassDeriv q x)) =
      -∑ a : Component N, ∑ b : Component N,
        (mirrorMat N p a * mirrorMat N q b) • grassDeriv a (grassDeriv b (θ x)) := by
  rw [mirror_grassDeriv hθ p (grassDeriv q x), grassParity_grassDeriv, mirror_neg hθ,
    mirror_grassDeriv hθ q (grassParity x), grassParity_involutive, neg_neg]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [map_smul, smul_smul]

lemma mirror_form {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ) (K : FieldOp N) :
    θ (Paper.form K) = Paper.form (mirrorMat N * Kᴴ * mirrorMat N) := by
  unfold Paper.form
  rw [hθ.smul, mirror_sum_finset hθ]
  have h12 : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [map_div₀, map_one, map_ofNat]
  rw [h12]
  congr 1
  have hL : (∑ p : Component N, θ (∑ q : Component N, K p q • (gen p * gen q))) =
      ∑ p : Component N, ∑ q : Component N, ∑ a : Component N, ∑ b : Component N,
        (mirrorMat N a q * star (K p q) * mirrorMat N p b) • (gen a * gen b) := by
    apply Finset.sum_congr rfl; intro p _
    rw [mirror_sum_finset hθ]
    apply Finset.sum_congr rfl; intro q _
    rw [hθ.smul, hθ.mul, mirror_gen hθ q, mirror_gen hθ p, Finset.sum_mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [smul_mul_smul_comm, smul_smul]
    congr 1
    have htr : mirrorMat N q a = mirrorMat N a q := by
      have := congrFun (congrFun (mirrorMat_transpose (N := N)) a) q
      simpa using this
    rw [htr, Complex.star_def]
    ring
  rw [hL]
  calc
    _ = ∑ p : Component N, ∑ a : Component N, ∑ q : Component N, ∑ b : Component N, _ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Component N, ∑ p : Component N, ∑ q : Component N, ∑ b : Component N, _ :=
      Finset.sum_comm
    _ = ∑ a : Component N, ∑ p : Component N, ∑ b : Component N, ∑ q : Component N, _ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Component N, ∑ b : Component N, ∑ p : Component N, ∑ q : Component N, _ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Component N, ∑ b : Component N,
          (mirrorMat N * Kᴴ * mirrorMat N) a b • (gen a * gen b) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      simp_rw [← Finset.sum_smul]
      congr 1
      rw [Matrix.mul_apply]
      have hinner : ∀ p : Component N,
          (mirrorMat N * Kᴴ) a p * mirrorMat N p b =
          ∑ q : Component N, mirrorMat N a q * star (K p q) * mirrorMat N p b := by
        intro p
        rw [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro q _
        simp [Matrix.conjTranspose_apply]
      simp_rw [hinner]

lemma heat_add {n : Type} [Fintype n] [DecidableEq n] (C A B : Matrix n n ℂ) :
    heat C (A + B) = heat C A + heat C B := by
  have hform : Paper.form ((1 / 4 : ℂ) • (C * (A + B - star (A + B)))) =
      Paper.form ((1 / 4 : ℂ) • (C * (A - star A))) +
      Paper.form ((1 / 4 : ℂ) • (C * (B - star B))) := by
    rw [← form_add, ← smul_add, ← Matrix.mul_add, star_add]
    congr 2; abel
  apply LinearMap.ext; intro x
  unfold heat
  rw [hform]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, add_mul,
    star_add, Matrix.mul_add, Matrix.trace_add]
  have h2 : (∑ p : n, ∑ q : n,
      (-(1 / 2 : ℂ) * (C * star A * C + C * star B * C) p q) • (gen p * leftDeriv q x)) =
      (∑ p : n, ∑ q : n, (-(1 / 2 : ℂ) * (C * star A * C) p q) • (gen p * leftDeriv q x)) +
      (∑ p : n, ∑ q : n, (-(1 / 2 : ℂ) * (C * star B * C) p q) • (gen p * leftDeriv q x)) := by
    simp_rw [Matrix.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  have h3 : (∑ p : n, ∑ q : n,
      (-(1 / 2 : ℂ) * (star A * C + star B * C) p q) • leftDeriv p (leftDeriv q x)) =
      (∑ p : n, ∑ q : n, (-(1 / 2 : ℂ) * (star A * C) p q) • leftDeriv p (leftDeriv q x)) +
      (∑ p : n, ∑ q : n, (-(1 / 2 : ℂ) * (star B * C) p q) • leftDeriv p (leftDeriv q x)) := by
    simp_rw [Matrix.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  rw [h2, h3, add_div, add_smul]
  abel

lemma heat_zero {n : Type} [Fintype n] [DecidableEq n] (C : Matrix n n ℂ) :
    heat C 0 = 0 := by
  ext x
  unfold heat
  simp [Paper.form]

lemma heat_sum {n : Type} [Fintype n] [DecidableEq n] {ι : Type*} (s : Finset ι)
    (C : Matrix n n ℂ) (f : ι → Matrix n n ℂ) :
    heat C (∑ i ∈ s, f i) = ∑ i ∈ s, heat C (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [heat_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, heat_add, ih]

end MirrorGrassDeriv

/-! ## 3. Internal half-space heat actions (Master Lemmas A & B) -/

section HalfHeatActions

variable {N : ℕ+}

def SupportedOn (S : Lattice N → Prop) (M : FieldOp N) : Prop :=
  ∀ p q, M p q ≠ 0 → S p.1 ∧ S q.1

lemma supportedOn_star {S : Lattice N → Prop} {M : FieldOp N} (hM : SupportedOn S M) :
    SupportedOn S (star M) := by
  intro p q hne
  have h1 : M q p ≠ 0 := by
    intro h0; apply hne; simp [Matrix.star_apply, h0]
  exact (hM q p h1).symm

lemma supportedOn_onSpin_mul {S : Lattice N → Prop} {M : FieldOp N}
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hM : SupportedOn S M) :
    SupportedOn S (onSpin (N := N) A * M) := by
  intro ⟨x, s, a⟩ q hne
  rw [spin_mul_read] at hne
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hM (x, t, a) q (right_ne_zero_of_mul ht)

lemma supportedOn_mul_onSpin {S : Lattice N → Prop} {M : FieldOp N}
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hM : SupportedOn S M) :
    SupportedOn S (M * onSpin (N := N) A) := by
  intro p ⟨y, t, b⟩ hne
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hne
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨⟨s, a⟩, _, hsa⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hzy : z = y := by
    by_contra h
    apply hsa
    simp [onSpin, h]
  subst hzy
  exact hM p (z, s, a) (left_ne_zero_of_mul hsa)

lemma supportedOn_sub {S : Lattice N → Prop} {A B : FieldOp N}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A - B) := by
  intro p q hne
  by_cases ha : A p q = 0
  · apply hB p q; intro hb; apply hne; simp [ha, hb]
  · exact hA p q ha

lemma supportedOn_smul {S : Lattice N → Prop} {M : FieldOp N} (c : ℂ)
    (hM : SupportedOn S M) : SupportedOn S (c • M) := by
  intro p q hne
  exact hM p q (right_ne_zero_of_mul hne)

lemma gen_mem_halfSites {p : Component N} (hp : isHalfSite p.1) : gen p ∈ halfSites N :=
  Algebra.subset_adjoin ⟨p.1, p.2.1, p.2.2, hp, rfl⟩

/-- **Master Lemma A**: for `M` supported on `H⁻ × H⁻`, `heat C M` preserves `halfSites N`
and parity, and acts only on the right factor of `θ x * y`. -/
lemma heat_half_minus_mem (M : FieldOp N) (hM : SupportedOn isHalfSite M)
    {x : Grassmann N} (hx : x ∈ halfSites N) :
    heat (onSpin (N := N) chargeConj) M x ∈ halfSites N := by
  unfold heat
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, leftDeriv_eq_grassDeriv]
  refine sub_mem (add_mem (add_mem (mul_mem ?_ hx) ?_) ?_) (Subalgebra.smul_mem _ hx _)
  · unfold Paper.form
    refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun p _ =>
      Subalgebra.sum_mem _ fun q _ => ?_) _
    have hK := supportedOn_onSpin_mul chargeConj (supportedOn_sub hM (supportedOn_star hM))
    by_cases h0 : (onSpin (N := N) chargeConj * (M - star M)) p q = 0
    · simp [h0]
    · obtain ⟨hp, hq⟩ := hK p q h0
      exact Subalgebra.smul_mem _ (mul_mem (gen_mem_halfSites hp) (gen_mem_halfSites hq)) _
  · refine Subalgebra.sum_mem _ fun p _ => Subalgebra.sum_mem _ fun q _ => ?_
    have hK := supportedOn_mul_onSpin chargeConj
      (supportedOn_onSpin_mul chargeConj (supportedOn_star hM))
    by_cases h0 : (onSpin (N := N) chargeConj * star M * onSpin (N := N) chargeConj) p q = 0
    · simp [h0]
    · obtain ⟨hp, _⟩ := hK p q h0
      exact Subalgebra.smul_mem _ (mul_mem (gen_mem_halfSites hp) (grassDeriv_mem_halfSites q hx)) _
  · exact Subalgebra.sum_mem _ fun p _ => Subalgebra.sum_mem _ fun q _ =>
      Subalgebra.smul_mem _ (grassDeriv_mem_halfSites p (grassDeriv_mem_halfSites q hx)) _

lemma heat_ofParity {n : Type} [Fintype n] [DecidableEq n] (C M : Matrix n n ℂ)
    {s : ℤˣ} {x : Grass n} (hx : OfParity s x) : OfParity s (heat C M x) := by
  unfold heat
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, leftDeriv_eq_grassDeriv]
  have hOfAdd : ∀ {a b : Grass n}, OfParity s a → OfParity s b → OfParity s (a + b) := by
    intro a b ha hb; unfold OfParity at ha hb ⊢; rw [map_add, ha, hb, smul_add]
  have hOfSub : ∀ {a b : Grass n}, OfParity s a → OfParity s b → OfParity s (a - b) := by
    intro a b ha hb; unfold OfParity at ha hb ⊢; rw [map_sub, ha, hb, smul_sub]
  have hOfSmul : ∀ {c : ℂ} {a : Grass n}, OfParity s a → OfParity s (c • a) := by
    intro c a ha; unfold OfParity at ha ⊢; rw [map_smul, ha, smul_comm]
  have hOfSum : ∀ (f : n → Grass n), (∀ i, OfParity s (f i)) → OfParity s (∑ i : n, f i) := by
    intro f hf
    unfold OfParity; rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => hf i
  have hform : OfParity 1 (Paper.form ((1 / 4 : ℂ) • (C * (M - star M)))) := by
    unfold OfParity; rw [involute_eq_grassParity, grassParity_form]; simp
  refine hOfSub (hOfAdd (hOfAdd ?_ ?_) ?_) (hOfSmul hx)
  · simpa using ofParity_mul hform hx
  · refine hOfSum _ fun p => hOfSum _ fun q => hOfSmul ?_
    simpa using gen_mul_ofParity p (grassDeriv_ofParity q hx)
  · refine hOfSum _ fun p => hOfSum _ fun q => hOfSmul ?_
    simpa using grassDeriv_ofParity p (grassDeriv_ofParity q hx)

lemma heat_half_minus_action (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    (M : FieldOp N) (hM : SupportedOn isHalfSite M)
    {x : Grassmann N} (hx : x ∈ halfSites N) (y : Grassmann N) :
    heat (onSpin (N := N) chargeConj) M (θ x * y) = θ x * heat (onSpin (N := N) chargeConj) M y := by
  unfold heat
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, leftDeriv_eq_grassDeriv,
    mul_sub, mul_add, Finset.mul_sum, mul_smul_comm]
  congr 1
  · congr 1
    · congr 1
      · have hcomm : Paper.form ((1 / 4 : ℂ) •
            (onSpin (N := N) chargeConj * M - onSpin (N := N) chargeConj * star M)) * θ x =
            θ x * Paper.form ((1 / 4 : ℂ) •
            (onSpin (N := N) chargeConj * M - onSpin (N := N) chargeConj * star M)) :=
          ofParity_one_comm (by unfold OfParity; rw [involute_eq_grassParity, grassParity_form]; simp) (θ x)
        rw [← mul_assoc, hcomm, mul_assoc]
      · apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        have hK := supportedOn_mul_onSpin chargeConj
          (supportedOn_onSpin_mul chargeConj (supportedOn_star hM))
        by_cases h0 : (onSpin (N := N) chargeConj * star M * onSpin (N := N) chargeConj) p q = 0
        · simp [h0]
        · obtain ⟨_, hq⟩ := hK p q h0
          congr 1
          rw [grassDeriv_mul, grassDeriv_mirror_eq_zero_of_half P hP hN hθ hq hx, zero_mul, add_zero,
            ← mul_assoc]
          have hcomm : gen p * grassParity (θ x) = θ x * gen p := by
            have h1 := ofParity_neg_one_comm (x := gen p)
              (by unfold OfParity; rw [involute_gen]; simp) (grassParity (θ x))
            simpa only [grassParity_involutive] using h1
          rw [hcomm, mul_assoc]
    · apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      have hK := supportedOn_mul_onSpin chargeConj (supportedOn_star hM)
      by_cases h0 : (star M * onSpin (N := N) chargeConj) p q = 0
      · simp [h0]
      · obtain ⟨hp, hq⟩ := hK p q h0
        congr 1
        rw [grassDeriv_mul, grassDeriv_mirror_eq_zero_of_half P hP hN hθ hq hx, zero_mul, add_zero,
          grassDeriv_mul, grassDeriv_grassParity,
          grassDeriv_mirror_eq_zero_of_half P hP hN hθ hp hx, map_zero, neg_zero, zero_mul,
          add_zero, grassParity_involutive]

private lemma mirrorMat_conj_mul (A B : FieldOp N) :
    mirrorMat N * (A * B) * mirrorMat N =
      (mirrorMat N * A * mirrorMat N) * (mirrorMat N * B * mirrorMat N) := by
  calc
    mirrorMat N * (A * B) * mirrorMat N
        = mirrorMat N * A * 1 * B * mirrorMat N := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = mirrorMat N * A * (mirrorMat N * mirrorMat N) * B * mirrorMat N := by rw [mirrorMat_sq]
    _ = (mirrorMat N * A * mirrorMat N) * (mirrorMat N * B * mirrorMat N) := by
          simp only [Matrix.mul_assoc]

/-- **Master Lemma B**: mirror conjugation of `heat (onSpin chargeConj) M`. -/
lemma mirror_heat_eq (M : FieldOp N)
    (hCM : (onSpin (N := N) chargeConj * M)ᵀ = -(onSpin (N := N) chargeConj * M))
    (hCMs : (onSpin (N := N) chargeConj * star M)ᵀ = -(onSpin (N := N) chargeConj * star M))
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ) (x : Grassmann N) :
    θ (heat (onSpin (N := N) chargeConj) M x) =
      heat (onSpin (N := N) chargeConj) (mirrorMat N * M.map star * mirrorMat N) (θ x) := by
  let C : FieldOp N := onSpin (N := N) chargeConj
  let R : FieldOp N := mirrorMat N
  let M' : FieldOp N := R * M.map star * R
  have hR_sq : R * R = 1 := mirrorMat_sq
  have hR_tr : Rᵀ = R := mirrorMat_transpose
  have hR_st : star R = R := mirrorMat_star
  have hRCR : R * C * R = -C := mirrorMat_charge
  have hC_real : C.map star = C := by
    rw [show C = onSpin (N := N) chargeConj from rfl, spin_conj, charge_conj]
  have hC_tr : Cᵀ = -C := by rw [spin_transpose, charge_skew, spin_neg]
  have hC_st : star C = -C := by
    ext p q
    rw [Matrix.star_apply]
    have htr : C q p = -C p q := by
      have := congrFun (congrFun hC_tr p) q; simpa using this
    rw [htr, star_neg]
    have hr := congrFun (congrFun hC_real p) q
    simpa using congrArg Neg.neg hr
  have hmap_mul : ∀ A B : FieldOp N, (A * B).map star = A.map star * B.map star := fun A B => by
    ext p q; simp [Matrix.mul_apply, map_sum, map_mul]
  have hM'_st : star M' = R * (star M).map star * R := by
    have hst : star (M.map star) = (star M).map star := by ext p q; simp [Matrix.star_apply]
    change star (R * M.map star * R) = _
    rw [star_mul, star_mul, hR_st, hst, Matrix.mul_assoc]
  have hMC : M * C = C * (star M).map star := by
    have h1 := hCMs
    rw [Matrix.transpose_mul, hC_tr, Matrix.mul_neg, neg_inj] at h1
    have h2 := congrArg (Matrix.map · star) h1
    rw [hmap_mul, hmap_mul, hC_real] at h2
    have hst : (star M)ᵀ.map star = M := by ext p q; simp [Matrix.star_apply]
    rwa [hst] at h2
  have hMsC : star M * C = C * M.map star := by
    have h1 := hCM
    rw [Matrix.transpose_mul, hC_tr, Matrix.mul_neg, neg_inj] at h1
    have h2 := congrArg (Matrix.map · star) h1
    rw [hmap_mul, hmap_mul, hC_real] at h2
    have hst : Mᵀ.map star = star M := by ext p q; simp [Matrix.star_apply]
    rwa [hst] at h2
  have hθ_sub : ∀ a b : Grassmann N, θ (a - b) = θ a - θ b := fun a b => by
    rw [sub_eq_add_neg, hθ.add, mirror_neg hθ, ← sub_eq_add_neg]
  unfold heat
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, leftDeriv_eq_grassDeriv]
  rw [hθ_sub, hθ.add, hθ.add]
  congr 1
  · congr 1
    · congr 1
      · -- Term 1: form
        rw [hθ.mul, mirror_form hθ]
        have hcomm : θ x * Paper.form (R * ((1 / 4 : ℂ) • (C * (M - star M)))ᴴ * R) =
            Paper.form (R * ((1 / 4 : ℂ) • (C * (M - star M)))ᴴ * R) * θ x :=
          (ofParity_one_comm (by unfold OfParity; rw [involute_eq_grassParity, grassParity_form]; simp) (θ x)).symm
        rw [hcomm]
        congr 2
        have h1 : ((1 / 4 : ℂ) • (C * (M - star M)))ᴴ = (1 / 4 : ℂ) • ((M - star M) * C) := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
          change star (1 / 4 : ℂ) • (star (M - star M) * star C) = _
          rw [star_sub, star_star, hC_st, Matrix.mul_neg, ← Matrix.neg_mul, neg_sub]
          have h14 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
            rw [Complex.star_def, map_div₀, map_one, map_ofNat]
          rw [h14]
        have hmat : R * ((M - star M) * C) * R = C * (M' - star M') := by
          rw [Matrix.sub_mul, hMC, hMsC, ← Matrix.mul_sub, mirrorMat_conj_mul, hRCR,
            Matrix.mul_sub, Matrix.sub_mul, show R * M.map star * R = M' from rfl, ← hM'_st,
            Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
        rw [h1, mul_smul_comm, smul_mul_assoc, hmat]
      · -- Term 2: `ψ ∂`
        rw [mirror_sum_finset hθ]
        have hT2 : (∑ p : Component N, θ (∑ q : Component N,
            (-(1 / 2 : ℂ) * (C * star M * C) p q) • (gen p * grassDeriv q x))) =
            ∑ p : Component N, ∑ q : Component N, ∑ a : Component N, ∑ b : Component N,
              (-(1 / 2 : ℂ) * (R a p * star ((C * star M * C) p q) * R q b)) •
                (gen a * grassDeriv b (θ x)) := by
          apply Finset.sum_congr rfl; intro p _
          rw [mirror_sum_finset hθ]
          apply Finset.sum_congr rfl; intro q _
          rw [hθ.smul, mirror_gen_mul_grassDeriv hθ, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [smul_smul]
          congr 1
          have htr : mirrorMat N p a = mirrorMat N a p := by
            have := congrFun (congrFun hR_tr a) p; simpa [R] using this
          rw [htr, map_mul]
          have hhalf : conj (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
            rw [map_neg, map_div₀, map_one, map_ofNat]
          rw [hhalf, ← Complex.star_def]
          change (-(1 / 2 : ℂ)) * star ((C * star M * C) p q) * (R a p * R q b) = _
          ring
        rw [hT2]
        calc
          _ = ∑ p : Component N, ∑ a : Component N, ∑ q : Component N, ∑ b : Component N, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Component N, ∑ p : Component N, ∑ q : Component N, ∑ b : Component N, _ :=
            Finset.sum_comm
          _ = ∑ a : Component N, ∑ p : Component N, ∑ b : Component N, ∑ q : Component N, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Component N, ∑ b : Component N, ∑ p : Component N, ∑ q : Component N, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Component N, ∑ b : Component N,
                (-(1 / 2 : ℂ) * (C * star M' * C) a b) • (gen a * grassDeriv b (θ x)) := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            simp_rw [← Finset.sum_smul]
            congr 1
            have hmat : R * (C * star M * C).map star * R = C * star M' * C := by
              rw [hmap_mul, hmap_mul, hC_real, mirrorMat_conj_mul, mirrorMat_conj_mul, hRCR,
                ← hM'_st]
              simp
            rw [← hmat, Matrix.mul_apply, Finset.mul_sum]
            have hinner : ∀ q : Component N,
                -(1 / 2 : ℂ) * ((R * (C * star M * C).map star) a q * R q b) =
                ∑ p : Component N, -(1 / 2 : ℂ) * (R a p * star ((C * star M * C) p q) * R q b) := by
              intro q
              rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _
              simp [Matrix.map_apply]
            simp_rw [hinner]
            exact Finset.sum_comm
    · -- Term 3: `∂ ∂`
      rw [mirror_sum_finset hθ]
      have hT3 : (∑ p : Component N, θ (∑ q : Component N,
          (-(1 / 2 : ℂ) * (star M * C) p q) • grassDeriv p (grassDeriv q x))) =
          ∑ p : Component N, ∑ q : Component N, ∑ a : Component N, ∑ b : Component N,
            ((1 / 2 : ℂ) * (R a p * star ((star M * C) p q) * R q b)) •
              grassDeriv a (grassDeriv b (θ x)) := by
        apply Finset.sum_congr rfl; intro p _
        rw [mirror_sum_finset hθ]
        apply Finset.sum_congr rfl; intro q _
        rw [hθ.smul, mirror_grassDeriv_grassDeriv hθ, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro b _
        rw [smul_smul, ← neg_smul]
        congr 1
        have htr : mirrorMat N p a = mirrorMat N a p := by
          have := congrFun (congrFun hR_tr a) p; simpa [R] using this
        rw [htr, map_mul]
        have hhalf : conj (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
          rw [map_neg, map_div₀, map_one, map_ofNat]
        rw [hhalf, ← Complex.star_def]
        change -((-(1 / 2 : ℂ)) * star ((star M * C) p q) * (R a p * R q b)) = _
        ring
      rw [hT3]
      calc
        _ = ∑ p : Component N, ∑ a : Component N, ∑ q : Component N, ∑ b : Component N, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Component N, ∑ p : Component N, ∑ q : Component N, ∑ b : Component N, _ :=
          Finset.sum_comm
        _ = ∑ a : Component N, ∑ p : Component N, ∑ b : Component N, ∑ q : Component N, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Component N, ∑ b : Component N, ∑ p : Component N, ∑ q : Component N, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Component N, ∑ b : Component N,
              (-(1 / 2 : ℂ) * (star M' * C) a b) • grassDeriv a (grassDeriv b (θ x)) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          simp_rw [← Finset.sum_smul]
          congr 1
          have hmat : -(R * (star M * C).map star * R) = star M' * C := by
            rw [hmap_mul, hC_real, mirrorMat_conj_mul, hRCR, ← hM'_st]
            simp
          rw [← hmat, Matrix.neg_apply, mul_neg, neg_mul, neg_neg, Matrix.mul_apply, Finset.mul_sum]
          have hinner : ∀ q : Component N,
              (1 / 2 : ℂ) * ((R * (star M * C).map star) a q * R q b) =
              ∑ p : Component N, (1 / 2 : ℂ) * (R a p * star ((star M * C) p q) * R q b) := by
            intro q
            rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _
            simp [Matrix.map_apply]
          simp_rw [hinner]
          exact Finset.sum_comm
  · -- Term 4: scalar trace
    rw [hθ.smul]
    congr 1
    have htr : star (Matrix.trace M) = Matrix.trace M' := by
      calc
        star (Matrix.trace M) = Matrix.trace (M.map star) := by
          simp [Matrix.trace]
        _ = Matrix.trace (R * M.map star * R) := by
          rw [Matrix.trace_mul_cycle, hR_sq, one_mul]
    rw [map_div₀, ← Complex.star_def, htr]
    congr 1
    exact map_ofNat (starRingEnd ℂ) 4

lemma supportedOn_mirror_conj (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {M : FieldOp N} (hM : SupportedOn isHalfSite M) :
    SupportedOn (fun z => ¬ isHalfSite z) (mirrorMat N * M.map star * mirrorMat N) := by
  intro ⟨x, α, a⟩ ⟨y, β, b⟩ hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨⟨z₂, γ₂, c₂⟩, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hR2 : mirrorMat N (z₂, γ₂, c₂) (y, β, b) ≠ 0 := right_ne_zero_of_mul h2
  have hz₂ : y = mirrorGluinoSite z₂ := by
    by_contra h; apply hR2; simp [mirrorMat, h]
  have h1 : (mirrorMat N * M.map star) (x, α, a) (z₂, γ₂, c₂) ≠ 0 := left_ne_zero_of_mul h2
  rw [Matrix.mul_apply] at h1
  obtain ⟨⟨z₁, γ₁, c₁⟩, _, h1'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have hR1 : mirrorMat N (x, α, a) (z₁, γ₁, c₁) ≠ 0 := left_ne_zero_of_mul h1'
  have hz₁ : z₁ = mirrorGluinoSite x := by
    by_contra h; apply hR1; simp [mirrorMat, h]
  have hMne : M (z₁, γ₁, c₁) (z₂, γ₂, c₂) ≠ 0 := by
    intro h0; apply right_ne_zero_of_mul h1'; simp [h0]
  obtain ⟨h1s, h2s⟩ := hM (z₁, γ₁, c₁) (z₂, γ₂, c₂) hMne
  subst hz₁; subst hz₂
  exact ⟨(isHalfSite_mirror_iff P hP hN x).mp h1s,
         by dsimp only; rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr h2s⟩

lemma heat_half_plus_action {M' : FieldOp N}
    (hM' : SupportedOn (fun z => ¬ isHalfSite z) M')
    (u : Grassmann N) {y : Grassmann N} (hy : y ∈ halfSites N) :
    heat (onSpin (N := N) chargeConj) M' (u * y) =
      heat (onSpin (N := N) chargeConj) M' u * y := by
  unfold heat
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, leftDeriv_eq_grassDeriv,
    sub_mul, add_mul, Finset.sum_mul, smul_mul_assoc]
  congr 1
  · congr 1
    · congr 1
      · rw [mul_assoc]
      · apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        have hK := supportedOn_mul_onSpin chargeConj
          (supportedOn_onSpin_mul chargeConj (supportedOn_star hM'))
        by_cases h0 : (onSpin (N := N) chargeConj * star M' * onSpin (N := N) chargeConj) p q = 0
        · simp [h0]
        · obtain ⟨_, hq⟩ := hK p q h0
          congr 1
          rw [grassDeriv_mul, grassDeriv_eq_zero_of_not_half hq hy, mul_zero, zero_add, mul_assoc]
    · apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      have hK := supportedOn_mul_onSpin chargeConj (supportedOn_star hM')
      by_cases h0 : (star M' * onSpin (N := N) chargeConj) p q = 0
      · simp [h0]
      · obtain ⟨hp, hq⟩ := hK p q h0
        congr 1
        rw [grassDeriv_mul, grassDeriv_eq_zero_of_not_half hq hy, mul_zero, zero_add,
          grassDeriv_mul, grassDeriv_eq_zero_of_not_half hp hy, mul_zero, zero_add]

end HalfHeatActions

/-! ## 4. Crossing-bond Grassmann operators (Master Lemma C) -/

section CrossHeatAction

variable {N : ℕ+}

def crossOp (y : Lattice N) (u : Fin 3 → ℂ) (a b : Fin 4 → ℂ) :
    Grassmann N →ₗ[ℂ] Grassmann N :=
  ∑ col : Fin 3, u col •
    (∑ α : Fin 4, a α • LinearMap.mulLeft ℂ (gen (y, α, col)) +
     ∑ α : Fin 4, b α • leftDeriv (y, α, col))

lemma crossOp_mem_and_parity {y : Lattice N} (hy : isHalfSite y)
    (u : Fin 3 → ℂ) (a b : Fin 4 → ℂ) {s : ℤˣ} {x : Grassmann N}
    (hx : x ∈ halfSites N) (hs : OfParity s x) :
    crossOp y u a b x ∈ halfSites N ∧ OfParity (-s) (crossOp y u a b x) := by
  unfold crossOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, leftDeriv_eq_grassDeriv]
  refine ⟨?_, ?_⟩
  · refine Subalgebra.sum_mem _ fun col _ => Subalgebra.smul_mem _ (add_mem ?_ ?_) _
    · exact Subalgebra.sum_mem _ fun α _ =>
        Subalgebra.smul_mem _ (mul_mem (gen_mem_halfSites (p := (y, α, col)) hy) hx) _
    · exact Subalgebra.sum_mem _ fun α _ =>
        Subalgebra.smul_mem _ (grassDeriv_mem_halfSites (y, α, col) hx) _
  · unfold OfParity
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro col _
    rw [map_smul, smul_comm]
    congr 1
    rw [map_add, smul_add, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro α _
      rw [map_smul, gen_mul_ofParity (y, α, col) hs, smul_comm]
    · apply Finset.sum_congr rfl; intro α _
      rw [map_smul, grassDeriv_ofParity (y, α, col) hs, smul_comm]

lemma grassDeriv_anticomm {n : Type} [DecidableEq n] (p q : n) (x : Grass n) :
    grassDeriv p (grassDeriv q x) = -grassDeriv q (grassDeriv p x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [grassDeriv_algebraMap]
  | ι v =>
    rw [grassDeriv_ι, grassDeriv_ι, grassDeriv_algebraMap, grassDeriv_algebraMap, neg_zero]
  | mul a b ha hb =>
    rw [grassDeriv_mul, grassDeriv_mul, map_add, map_add, grassDeriv_mul, grassDeriv_mul,
      grassDeriv_mul, grassDeriv_mul, grassDeriv_grassParity, grassDeriv_grassParity,
      grassParity_grassDeriv, grassParity_grassDeriv, ha, hb]
    noncomm_ring
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]

lemma crossOp_mirror_mul (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {y : Lattice N} (hy : isHalfSite y)
    (ui vj : Fin 3 → ℂ) (hui : ∀ c, star (ui c) = ui c)
    (a b : Fin 4 → ℂ) (ha : ∀ α, star (a α) = a α) (hb : ∀ α, star (b α) = b α)
    {s : ℤˣ} {x x' : Grassmann N} (hx : x ∈ halfSites N) (hx' : x' ∈ halfSites N)
    (hsx : OfParity s x) :
    θ (crossOp y ui a b x) * crossOp y vj a b x' =
      ∑ col₁ : Fin 3, ∑ col₂ : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        (ui col₁ * vj col₂) •
          ((((∑ α : Fin 4, mirrorSpin γ α * a α) * a β) •
              (gen (mirrorGluinoSite y, γ, col₁) * gen (y, β, col₂) * (θ x * x'))) +
           (((∑ α : Fin 4, mirrorSpin γ α * a α) * b β) •
              (gen (mirrorGluinoSite y, γ, col₁) * grassDeriv (y, β, col₂) (θ x * x'))) +
           ((a β * (∑ α : Fin 4, mirrorSpin γ α * b α)) •
              (gen (y, β, col₂) * grassDeriv (mirrorGluinoSite y, γ, col₁) (θ x * x'))) -
           (((∑ α : Fin 4, mirrorSpin γ α * b α) * b β) •
              grassDeriv (mirrorGluinoSite y, γ, col₁) (grassDeriv (y, β, col₂) (θ x * x')))) := by
  let xP : Lattice N := mirrorGluinoSite y
  have hxP_not : ¬ isHalfSite xP := by
    rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr hy
  have hs_mul : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hθx_par : OfParity s (θ x) := mirror_ofParity hθ hsx
  have hθx_gp : grassParity (θ x) = ((s : ℤ) : ℂ) • θ x := by
    rw [← involute_eq_grassParity, hθx_par]
  have hL_exp : θ (crossOp y ui a b x) =
      ∑ col₁ : Fin 3, ∑ γ : Fin 4, ui col₁ •
        ((((s : ℤ) : ℂ) * ∑ α : Fin 4, mirrorSpin γ α * a α) • (gen (xP, γ, col₁) * θ x) +
         (-(((s : ℤ) : ℂ) * ∑ α : Fin 4, mirrorSpin γ α * b α)) •
           grassDeriv (xP, γ, col₁) (θ x)) := by
    unfold crossOp
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, leftDeriv_eq_grassDeriv]
    rw [mirror_sum_finset hθ]
    apply Finset.sum_congr rfl; intro col₁ _
    rw [hθ.smul, ← Complex.star_def, hui col₁, hθ.add, mirror_sum_finset hθ, mirror_sum_finset hθ,
      ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ α : Fin 4, θ (a α • (gen (y, α, col₁) * x)) =
          ∑ γ : Fin 4, (((s : ℤ) : ℂ) * (mirrorSpin γ α * a α)) • (gen (xP, γ, col₁) * θ x) := by
        intro α
        rw [hθ.smul, ← Complex.star_def, ha α, hθ.mul]
        have hcomm : θ x * θ (gen (y, α, col₁)) = ((s : ℤ) : ℂ) • (θ (gen (y, α, col₁)) * θ x) := by
          have hg : OfParity (-1) (θ (gen (y, α, col₁))) :=
            mirror_ofParity hθ (by unfold OfParity; rw [involute_gen]; simp)
          rw [ofParity_mul_comm hθx_par hg]
          rcases Int.units_eq_one_or s with rfl | rfl <;> simp
        rw [hcomm]
        change a α • ((s : ℤ) : ℂ) • (θ (gluino (y, α, col₁)) * θ x) = _
        rw [hθ.gluino, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro γ _
        rw [smul_mul_assoc, smul_smul, smul_smul]
        congr 1
        simp only [mirrorSpin, Matrix.neg_apply]
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro γ _
      rw [Finset.mul_sum, Finset.sum_smul]
    · have h2 : ∀ α : Fin 4, θ (b α • grassDeriv (y, α, col₁) x) =
          ∑ γ : Fin 4, (-(((s : ℤ) : ℂ) * (mirrorSpin γ α * b α))) •
            grassDeriv (xP, γ, col₁) (θ x) := by
        intro α
        rw [hθ.smul, ← Complex.star_def, hb α, mirror_grassDeriv hθ, ← mirror_grassParity hθ,
          hθx_gp, Fintype.sum_prod_type, Finset.sum_eq_single xP]
        · rw [Fintype.sum_prod_type, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro γ _
          rw [Finset.sum_eq_single col₁]
          · simp only [xP, mirrorMat, Matrix.of_apply, and_self, ↓reduceIte, map_smul, smul_smul,
              ← neg_smul]
            congr 1; ring
          · intro c _ hc; simp [mirrorMat, hc]
          · simp
        · intro z _ hz
          apply Finset.sum_eq_zero; intro ⟨γ, c⟩ _; simp [mirrorMat, xP, hz]
        · simp
      simp_rw [h2]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro γ _
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_smul]
  have hR_exp : crossOp y vj a b x' =
      ∑ col₂ : Fin 3, ∑ β : Fin 4, vj col₂ •
        (a β • (gen (y, β, col₂) * x') + b β • grassDeriv (y, β, col₂) x') := by
    unfold crossOp
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, leftDeriv_eq_grassDeriv]
    apply Finset.sum_congr rfl; intro col₂ _
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
  rw [hL_exp, hR_exp, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro col₁ _
  apply Finset.sum_congr rfl; intro col₂ _
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro γ _
  apply Finset.sum_congr rfl; intro β _
  rw [smul_mul_smul_comm]
  congr 1
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm]
  have hT1 : (gen (xP, γ, col₁) * θ x) * (gen (y, β, col₂) * x') =
      ((s : ℤ) : ℂ) • (gen (xP, γ, col₁) * gen (y, β, col₂) * (θ x * x')) := by
    have hcomm : θ x * gen (y, β, col₂) = ((s : ℤ) : ℂ) • (gen (y, β, col₂) * θ x) := by
      have hg : OfParity (-1) (gen (y, β, col₂)) := by
        unfold OfParity; rw [involute_gen]; simp
      rw [ofParity_mul_comm hθx_par hg]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    calc
      (gen (xP, γ, col₁) * θ x) * (gen (y, β, col₂) * x')
          = gen (xP, γ, col₁) * (θ x * gen (y, β, col₂)) * x' := by noncomm_ring
      _ = gen (xP, γ, col₁) * (((s : ℤ) : ℂ) • (gen (y, β, col₂) * θ x)) * x' := by rw [hcomm]
      _ = ((s : ℤ) : ℂ) • (gen (xP, γ, col₁) * gen (y, β, col₂) * (θ x * x')) := by
            rw [mul_smul_comm, smul_mul_assoc]; congr 1; noncomm_ring
  have hT2 : (gen (xP, γ, col₁) * θ x) * grassDeriv (y, β, col₂) x' =
      ((s : ℤ) : ℂ) • (gen (xP, γ, col₁) * grassDeriv (y, β, col₂) (θ x * x')) := by
    have hd : grassDeriv (y, β, col₂) (θ x * x') =
        ((s : ℤ) : ℂ) • (θ x * grassDeriv (y, β, col₂) x') := by
      rw [grassDeriv_mul, grassDeriv_mirror_eq_zero_of_half P hP hN hθ hy hx, zero_mul, add_zero,
        hθx_gp, smul_mul_assoc]
    rw [hd, mul_smul_comm, smul_smul, hs_mul, one_smul, mul_assoc]
  have hT3 : grassDeriv (xP, γ, col₁) (θ x) * (gen (y, β, col₂) * x') =
      (-((s : ℤ) : ℂ)) • (gen (y, β, col₂) * grassDeriv (xP, γ, col₁) (θ x * x')) := by
    have hd_par : OfParity (-s) (grassDeriv (xP, γ, col₁) (θ x)) :=
      grassDeriv_ofParity (xP, γ, col₁) hθx_par
    have hg : OfParity (-1) (gen (y, β, col₂)) := by
      unfold OfParity; rw [involute_gen]; simp
    have hcomm : grassDeriv (xP, γ, col₁) (θ x) * gen (y, β, col₂) =
        (-((s : ℤ) : ℂ)) • (gen (y, β, col₂) * grassDeriv (xP, γ, col₁) (θ x)) := by
      rw [ofParity_mul_comm hd_par hg]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    have hd : grassDeriv (xP, γ, col₁) (θ x * x') = grassDeriv (xP, γ, col₁) (θ x) * x' := by
      rw [grassDeriv_mul, grassDeriv_eq_zero_of_not_half hxP_not hx', mul_zero, zero_add]
    rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc, hd]
  have hT4 : grassDeriv (xP, γ, col₁) (θ x) * grassDeriv (y, β, col₂) x' =
      ((s : ℤ) : ℂ) • grassDeriv (xP, γ, col₁) (grassDeriv (y, β, col₂) (θ x * x')) := by
    have hd1 : grassDeriv (y, β, col₂) (θ x * x') =
        ((s : ℤ) : ℂ) • (θ x * grassDeriv (y, β, col₂) x') := by
      rw [grassDeriv_mul, grassDeriv_mirror_eq_zero_of_half P hP hN hθ hy hx, zero_mul, add_zero,
        hθx_gp, smul_mul_assoc]
    rw [hd1, map_smul, grassDeriv_mul,
      grassDeriv_eq_zero_of_not_half hxP_not (grassDeriv_mem_halfSites (y, β, col₂) hx'),
      mul_zero, zero_add, smul_smul, hs_mul, one_smul]
  rw [hT1, hT2, hT3, hT4]
  simp only [smul_smul]
  have hc1 : (((s : ℤ) : ℂ) * ∑ α : Fin 4, mirrorSpin γ α * a α) * a β * ((s : ℤ) : ℂ) =
      (∑ α : Fin 4, mirrorSpin γ α * a α) * a β := by
    calc
      _ = (((s : ℤ) : ℂ) * ((s : ℤ) : ℂ)) * ((∑ α : Fin 4, mirrorSpin γ α * a α) * a β) := by ring
      _ = _ := by rw [hs_mul, one_mul]
  have hc2 : (((s : ℤ) : ℂ) * ∑ α : Fin 4, mirrorSpin γ α * a α) * b β * ((s : ℤ) : ℂ) =
      (∑ α : Fin 4, mirrorSpin γ α * a α) * b β := by
    calc
      _ = (((s : ℤ) : ℂ) * ((s : ℤ) : ℂ)) * ((∑ α : Fin 4, mirrorSpin γ α * a α) * b β) := by ring
      _ = _ := by rw [hs_mul, one_mul]
  have hc3 : -(((s : ℤ) : ℂ) * ∑ α : Fin 4, mirrorSpin γ α * b α) * a β * -((s : ℤ) : ℂ) =
      a β * ∑ α : Fin 4, mirrorSpin γ α * b α := by
    calc
      _ = (((s : ℤ) : ℂ) * ((s : ℤ) : ℂ)) * (a β * ∑ α : Fin 4, mirrorSpin γ α * b α) := by ring
      _ = _ := by rw [hs_mul, one_mul]
  have hc4 : -(((s : ℤ) : ℂ) * ∑ α : Fin 4, mirrorSpin γ α * b α) * b β * ((s : ℤ) : ℂ) =
      -((∑ α : Fin 4, mirrorSpin γ α * b α) * b β) := by
    calc
      _ = -((((s : ℤ) : ℂ) * ((s : ℤ) : ℂ)) * ((∑ α : Fin 4, mirrorSpin γ α * b α) * b β)) := by ring
      _ = _ := by rw [hs_mul, one_mul]
  rw [hc1, hc2, hc3, hc4, neg_smul, sub_eq_add_neg]
  abel

/-- A single directed crossing bond connecting `x` and `y` (`x ≠ y`). -/
def bondMat (x y : Lattice N) (Sfwd Sbwd : Matrix (Fin 4) (Fin 4) ℂ)
    (G : Matrix (Fin 3) (Fin 3) ℂ) : FieldOp N :=
  Matrix.of fun p q =>
    (if p.1 = x ∧ q.1 = y then Sfwd p.2.1 q.2.1 * G p.2.2 q.2.2 else 0) +
    (if p.1 = y ∧ q.1 = x then Sbwd p.2.1 q.2.1 * G q.2.2 p.2.2 else 0)

lemma heat_bondMat_eval (x y : Lattice N) (hxy : x ≠ y)
    (Sfwd Sbwd : Matrix (Fin 4) (Fin 4) ℂ)
    (hSf : ∀ s t, star (Sfwd t s) = Sfwd s t)
    (hSb : ∀ s t, star (Sbwd t s) = Sbwd s t)
    (hsym : ∀ γ β, (chargeConj * (Sbwd - Sfwd)) β γ = -(chargeConj * (Sfwd - Sbwd)) γ β)
    (G : Matrix (Fin 3) (Fin 3) ℂ) (hG : ∀ a b, star (G a b) = G a b)
    (z : Grassmann N) :
    heat (onSpin (N := N) chargeConj) (bondMat x y Sfwd Sbwd G) z =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4, G a b •
        (((1 / 4 : ℂ) * (chargeConj * (Sfwd - Sbwd)) γ β) • (gen (x, γ, a) * gen (y, β, b) * z) +
         (-(1 / 2 : ℂ) * (chargeConj * Sbwd * chargeConj) γ β) •
           (gen (x, γ, a) * grassDeriv (y, β, b) z) +
         (-(1 / 2 : ℂ) * (chargeConj * Sfwd * chargeConj) β γ) •
           (gen (y, β, b) * grassDeriv (x, γ, a) z) +
         (-(1 / 2 : ℂ) * ((Sbwd * chargeConj) γ β - (Sfwd * chargeConj) β γ)) •
           grassDeriv (x, γ, a) (grassDeriv (y, β, b) z)) := by
  let M : FieldOp N := bondMat x y Sfwd Sbwd G
  have hM_star : star M = bondMat x y Sbwd Sfwd G := by
    ext ⟨u, s, c⟩ ⟨v, t, d⟩
    simp only [Matrix.star_apply, M, bondMat, Matrix.of_apply, star_add]
    rw [add_comm]
    congr 1
    · by_cases h : u = x ∧ v = y
      · rw [if_pos ⟨h.2, h.1⟩, if_pos h, star_mul, mul_comm, hSb, hG]
      · have h' : ¬ (v = y ∧ u = x) := fun hv => h ⟨hv.2, hv.1⟩
        rw [if_neg h', if_neg h, star_zero]
    · by_cases h : u = y ∧ v = x
      · rw [if_pos ⟨h.2, h.1⟩, if_pos h, star_mul, mul_comm, hSf, hG]
      · have h' : ¬ (v = x ∧ u = y) := fun hv => h ⟨hv.2, hv.1⟩
        rw [if_neg h', if_neg h, star_zero]
  have hM_tr : Matrix.trace M = 0 := by
    apply Finset.sum_eq_zero; intro ⟨u, s, c⟩ _
    simp only [Matrix.diag_apply, M, bondMat, Matrix.of_apply]
    have h1 : ¬ (u = x ∧ u = y) := fun h => hxy (h.1.symm.trans h.2)
    have h2 : ¬ (u = y ∧ u = x) := fun h => hxy (h.2.symm.trans h.1)
    simp [h1, h2]
  have honSpin_bond : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (S1 S2 : Matrix (Fin 4) (Fin 4) ℂ),
      onSpin (N := N) A * bondMat x y S1 S2 G * onSpin (N := N) B =
        bondMat x y (A * S1 * B) (A * S2 * B) G := by
    intro A B S1 S2
    ext ⟨u, s, c⟩ ⟨v, t, d⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
    · rw [Fintype.sum_prod_type]
      have h1 : ∀ t' : Fin 4,
          (∑ d' : Fin 3, (onSpin (N := N) A * bondMat x y S1 S2 G) (u, s, c) (v, t', d') *
            onSpin (N := N) B (v, t', d') (v, t, d)) =
          (onSpin (N := N) A * bondMat x y S1 S2 G) (u, s, c) (v, t', d) * B t' t := by
        intro t'
        rw [Finset.sum_eq_single d]
        · simp [onSpin]
        · intro d' _ hd'; simp [onSpin, Matrix.one_apply, hd']
        · simp
      simp_rw [h1, spin_mul_read]
      simp only [bondMat, Matrix.of_apply, mul_add, Finset.sum_add_distrib, add_mul]
      congr 1
      · by_cases h : u = x ∧ v = y
        · simp only [if_pos h, Matrix.mul_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro t' _
          apply Finset.sum_congr rfl; intro s' _
          ring
        · simp [h]
      · by_cases h : u = y ∧ v = x
        · simp only [if_pos h, Matrix.mul_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro t' _
          apply Finset.sum_congr rfl; intro s' _
          ring
        · simp [h]
    · intro w _ hw
      apply Finset.sum_eq_zero; intro ⟨t', d'⟩ _; simp [onSpin, hw]
    · simp
  have hsum_bond : ∀ (S1 S2 : Matrix (Fin 4) (Fin 4) ℂ) (F : Component N → Component N → Grassmann N),
      (∑ p : Component N, ∑ q : Component N, bondMat x y S1 S2 G p q • F p q) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        (S1 γ β * G a b) • F (x, γ, a) (y, β, b)) +
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        (S2 β γ * G a b) • F (y, β, b) (x, γ, a)) := by
    intro S1 S2 F
    simp only [bondMat, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type]
        have hinner : ∀ γ : Fin 4, ∀ a : Fin 3,
            (∑ q : Component N,
              (if x = x ∧ q.1 = y then S1 γ q.2.1 * G a q.2.2 else 0) • F (x, γ, a) q) =
            ∑ β : Fin 4, ∑ b : Fin 3, (S1 γ β * G a b) • F (x, γ, a) (y, β, b) := by
          intro γ a
          rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
          · rw [Fintype.sum_prod_type]; simp only [and_self, ↓reduceIte]
          · intro w _ hw; apply Finset.sum_eq_zero; intro ⟨β, b⟩ _
            simp only [hw, and_false, ↓reduceIte, zero_smul]
          · simp
        have hstep : (∑ γ : Fin 4, ∑ a : Fin 3, ∑ q : Component N,
            (if x = x ∧ q.1 = y then S1 γ q.2.1 * G a q.2.2 else 0) • F (x, γ, a) q) =
            ∑ γ : Fin 4, ∑ a : Fin 3, ∑ β : Fin 4, ∑ b : Fin 3,
              (S1 γ β * G a b) • F (x, γ, a) (y, β, b) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun a _ => hinner γ a
        rw [hstep]
        calc
          _ = ∑ γ : Fin 4, ∑ a : Fin 3, ∑ b : Fin 3, ∑ β : Fin 4, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Fin 3, ∑ γ : Fin 4, ∑ b : Fin 3, ∑ β : Fin 4, _ := Finset.sum_comm
          _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · intro w _ hw
        apply Finset.sum_eq_zero; intro ⟨γ, a⟩ _
        apply Finset.sum_eq_zero; intro q _
        simp only [hw, false_and, ↓reduceIte, zero_smul]
      · simp
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · rw [Fintype.sum_prod_type]
        have hinner : ∀ β : Fin 4, ∀ b : Fin 3,
            (∑ q : Component N,
              (if y = y ∧ q.1 = x then S2 β q.2.1 * G q.2.2 b else 0) • F (y, β, b) q) =
            ∑ γ : Fin 4, ∑ a : Fin 3, (S2 β γ * G a b) • F (y, β, b) (x, γ, a) := by
          intro β b
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Fintype.sum_prod_type]; simp only [and_self, ↓reduceIte]
          · intro w _ hw; apply Finset.sum_eq_zero; intro ⟨γ, a⟩ _
            simp only [hw, and_false, ↓reduceIte, zero_smul]
          · simp
        have hstep : (∑ β : Fin 4, ∑ b : Fin 3, ∑ q : Component N,
            (if y = y ∧ q.1 = x then S2 β q.2.1 * G q.2.2 b else 0) • F (y, β, b) q) =
            ∑ β : Fin 4, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ a : Fin 3,
              (S2 β γ * G a b) • F (y, β, b) (x, γ, a) :=
          Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => hinner β b
        rw [hstep]
        calc
          _ = ∑ β : Fin 4, ∑ b : Fin 3, ∑ a : Fin 3, ∑ γ : Fin 4, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b : Fin 3, ∑ β : Fin 4, ∑ a : Fin 3, ∑ γ : Fin 4, _ := Finset.sum_comm
          _ = ∑ b : Fin 3, ∑ a : Fin 3, ∑ β : Fin 4, ∑ γ : Fin 4, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ β : Fin 4, ∑ γ : Fin 4, _ := Finset.sum_comm
          _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · intro w _ hw
        apply Finset.sum_eq_zero; intro ⟨β, b⟩ _
        apply Finset.sum_eq_zero; intro q _
        simp only [hw, false_and, ↓reduceIte, zero_smul]
      · simp
  have hM_tr' : Matrix.trace (bondMat x y Sfwd Sbwd G) = 0 := hM_tr
  unfold heat
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, leftDeriv_eq_grassDeriv]
  rw [hM_tr', zero_div, zero_smul, sub_zero]
  have hT1 : Paper.form ((1 / 4 : ℂ) • (onSpin (N := N) chargeConj * (M - star M))) * z =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        G a b • (((1 / 4 : ℂ) * (chargeConj * (Sfwd - Sbwd)) γ β) •
          (gen (x, γ, a) * gen (y, β, b) * z)) := by
    have hdiff : M - star M = bondMat x y (Sfwd - Sbwd) (Sbwd - Sfwd) G := by
      rw [hM_star]; ext ⟨u, s, c⟩ ⟨v, t, d⟩
      simp only [Matrix.sub_apply, M, bondMat, Matrix.of_apply]
      by_cases h1 : u = x ∧ v = y
      · obtain ⟨hu, hv⟩ := h1
        simp [hu, hv, hxy, sub_mul]
      · by_cases h2 : u = y ∧ v = x
        · obtain ⟨hu, hv⟩ := h2
          simp [hu, hv, hxy.symm, sub_mul]
        · simp [h1, h2]
    have hCdiff : onSpin (N := N) chargeConj * (M - star M) =
        bondMat x y (chargeConj * (Sfwd - Sbwd)) (chargeConj * (Sbwd - Sfwd)) G := by
      have h := honSpin_bond chargeConj 1 (Sfwd - Sbwd) (Sbwd - Sfwd)
      simpa only [spin_one, Matrix.mul_one, hdiff] using h
    rw [hCdiff, form_smul_complex, smul_mul_assoc]
    unfold Paper.form
    rw [smul_mul_assoc, smul_smul, hsum_bond, add_mul, smul_add]
    simp_rw [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro β _
    rw [gen_anticomm (y, β, b) (x, γ, a), neg_mul, smul_neg, ← neg_smul, ← add_smul, hsym γ β]
    congr 1; ring
  have hT2 : (∑ p : Component N, ∑ q : Component N,
      (-(1 / 2 : ℂ) * (onSpin (N := N) chargeConj * star M * onSpin (N := N) chargeConj) p q) •
        (gen p * grassDeriv q z)) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        G a b • ((-(1 / 2 : ℂ) * (chargeConj * Sbwd * chargeConj) γ β) •
            (gen (x, γ, a) * grassDeriv (y, β, b) z) +
          (-(1 / 2 : ℂ) * (chargeConj * Sfwd * chargeConj) β γ) •
            (gen (y, β, b) * grassDeriv (x, γ, a) z)) := by
    have hCMC : onSpin (N := N) chargeConj * star M * onSpin (N := N) chargeConj =
        bondMat x y (chargeConj * Sbwd * chargeConj) (chargeConj * Sfwd * chargeConj) G := by
      rw [hM_star]; exact honSpin_bond chargeConj chargeConj Sbwd Sfwd
    rw [hCMC]
    simp_rw [mul_smul, ← Finset.smul_sum, hsum_bond]
    rw [smul_add]
    simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro β _
    rw [smul_add, smul_smul, smul_smul]
    congr 1 <;> (congr 1; ring)
  have hT3 : (∑ p : Component N, ∑ q : Component N,
      (-(1 / 2 : ℂ) * (star M * onSpin (N := N) chargeConj) p q) • grassDeriv p (grassDeriv q z)) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        G a b • ((-(1 / 2 : ℂ) * ((Sbwd * chargeConj) γ β - (Sfwd * chargeConj) β γ)) •
          grassDeriv (x, γ, a) (grassDeriv (y, β, b) z)) := by
    have hMC : star M * onSpin (N := N) chargeConj =
        bondMat x y (Sbwd * chargeConj) (Sfwd * chargeConj) G := by
      have h := honSpin_bond 1 chargeConj Sbwd Sfwd
      simpa only [spin_one, Matrix.one_mul, hM_star] using h
    rw [hMC]
    simp_rw [mul_smul, ← Finset.smul_sum, hsum_bond]
    rw [smul_add]
    simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro β _
    rw [grassDeriv_anticomm (y, β, b) (x, γ, a), smul_neg, ← neg_smul, ← add_smul]
    congr 1; ring
  rw [hT1, hT2, hT3]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro γ _
  apply Finset.sum_congr rfl; intro β _
  rw [← smul_add, ← smul_add]
  congr 1; abel

private lemma reorder_cross_sums {α : Type*} [AddCommMonoid α]
    (f : Fin 3 → Fin 2 → Fin 4 → Fin 3 → Fin 3 → Fin 4 → Fin 4 → α) :
    (∑ c, ∑ ch, ∑ k, ∑ a, ∑ b, ∑ γ, ∑ β, f c ch k a b γ β) =
    ∑ a, ∑ b, ∑ γ, ∑ β, ∑ c, ∑ ch, ∑ k, f c ch k a b γ β := by
  have h1 : ∀ c ch, (∑ k, ∑ a, ∑ b, ∑ γ, ∑ β, f c ch k a b γ β) =
      ∑ a, ∑ b, ∑ γ, ∑ β, ∑ k, f c ch k a b γ β := fun c ch => by
    calc
      _ = ∑ a, ∑ k, ∑ b, ∑ γ, ∑ β, f c ch k a b γ β := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ k, ∑ γ, ∑ β, f c ch k a b γ β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ γ, ∑ k, ∑ β, f c ch k a b γ β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ γ, ∑ β, ∑ k, f c ch k a b γ β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ c, (∑ ch, ∑ a, ∑ b, ∑ γ, ∑ β, ∑ k, f c ch k a b γ β) =
      ∑ a, ∑ b, ∑ γ, ∑ β, ∑ ch, ∑ k, f c ch k a b γ β := fun c => by
    calc
      _ = ∑ a, ∑ ch, ∑ b, ∑ γ, ∑ β, ∑ k, f c ch k a b γ β := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ ch, ∑ γ, ∑ β, ∑ k, f c ch k a b γ β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ γ, ∑ ch, ∑ β, ∑ k, f c ch k a b γ β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ γ, ∑ β, ∑ ch, ∑ k, f c ch k a b γ β :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [h2]
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ γ, ∑ β, ∑ ch, ∑ k, f c ch k a b γ β := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ γ, ∑ β, ∑ ch, ∑ k, f c ch k a b γ β :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ γ, ∑ c, ∑ β, ∑ ch, ∑ k, f c ch k a b γ β :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ γ, ∑ β, ∑ c, ∑ ch, ∑ k, f c ch k a b γ β :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma heat_bondMat_mid (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {y : Lattice N} (hy : isHalfSite y)
    (ui vj : Fin 3 → Fin 3 → ℂ)
    (hui : ∀ a c, star (ui a c) = ui a c) (hvj : ∀ b c, star (vj b c) = vj b c)
    {s : ℤˣ} {x x' : Grassmann N} (hx : x ∈ halfSites N) (hx' : x' ∈ halfSites N)
    (hsx : OfParity s x) :
    heat (onSpin (N := N) chargeConj)
        (bondMat (mirrorGluinoSite y) y (minusProj 3) (plusProj 3)
          (Matrix.of fun a b => ∑ c : Fin 3, ui a c * vj b c))
        (θ x * x') =
      ∑ c : Fin 3, ∑ ch : Fin 2, ∑ k : Fin 4,
        θ (crossOp y (fun a => ui a c) (aMid ch k) (bMid ch k) x) *
          crossOp y (fun b => vj b c) (aMid ch k) (bMid ch k) x' := by
  let xP := mirrorGluinoSite y
  have hxy : xP ≠ y := by
    intro h
    have hm := (isHalfSite_mirror_iff P hP hN y).mp
    change isHalfSite xP → ¬ isHalfSite y at hm
    rw [h] at hm
    exact hm hy hy
  let G : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b => ∑ c : Fin 3, ui a c * vj b c
  have hG : ∀ a b, star (G a b) = G a b := fun a b => by
    simp only [G, Matrix.of_apply, star_sum, star_mul, mul_comm, hui, hvj]
  have hsym : ∀ γ β, (chargeConj * (plusProj 3 - minusProj 3)) β γ =
      -(chargeConj * (minusProj 3 - plusProj 3)) γ β := by
    intro γ β
    rw [show plusProj 3 - minusProj 3 = -(minusProj 3 - plusProj 3) by abel,
      Matrix.mul_neg, Matrix.neg_apply, charge_minus_plus_sub]
    have ht := congrFun (congrFun mirrorSpin_transpose γ) β
    simpa using congrArg Neg.neg ht
  rw [heat_bondMat_eval xP y hxy (minusProj 3) (plusProj 3) minusProj_three_star_entry
    plusProj_three_star_entry hsym G hG (θ x * x')]
  have hR : (∑ c : Fin 3, ∑ ch : Fin 2, ∑ k : Fin 4,
      θ (crossOp y (fun a => ui a c) (aMid ch k) (bMid ch k) x) *
        crossOp y (fun b => vj b c) (aMid ch k) (bMid ch k) x') =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        G a b •
          (((1 / 4 : ℂ) * mirrorSpin γ β) • (gen (xP, γ, a) * gen (y, β, b) * (θ x * x')) +
           ((1 / 2 : ℂ) * minusProj 3 γ β) • (gen (xP, γ, a) * grassDeriv (y, β, b) (θ x * x')) +
           ((1 / 2 : ℂ) * plusProj 3 β γ) • (gen (y, β, b) * grassDeriv (xP, γ, a) (θ x * x')) -
           ((chargeConj * minusProj 3) γ β) •
             grassDeriv (xP, γ, a) (grassDeriv (y, β, b) (θ x * x'))) := by
    have hstep : ∀ c ch k,
        θ (crossOp y (fun a => ui a c) (aMid ch k) (bMid ch k) x) *
          crossOp y (fun b => vj b c) (aMid ch k) (bMid ch k) x' =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
          (ui a c * vj b c) •
            ((((∑ α : Fin 4, mirrorSpin γ α * aMid ch k α) * aMid ch k β) •
                (gen (xP, γ, a) * gen (y, β, b) * (θ x * x'))) +
             (((∑ α : Fin 4, mirrorSpin γ α * aMid ch k α) * bMid ch k β) •
                (gen (xP, γ, a) * grassDeriv (y, β, b) (θ x * x'))) +
             ((aMid ch k β * (∑ α : Fin 4, mirrorSpin γ α * bMid ch k α)) •
                (gen (y, β, b) * grassDeriv (xP, γ, a) (θ x * x'))) -
             (((∑ α : Fin 4, mirrorSpin γ α * bMid ch k α) * bMid ch k β) •
                grassDeriv (xP, γ, a) (grassDeriv (y, β, b) (θ x * x')))) := fun c ch k =>
      crossOp_mirror_mul P hP hN hθ hy _ _ (fun a => hui a c) (aMid ch k) (bMid ch k)
        (aMid_real ch k) (bMid_real ch k) hx hx' hsx
    simp_rw [hstep]
    rw [reorder_cross_sums]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro β _
    simp_rw [← Finset.smul_sum, ← Finset.sum_smul]
    congr 1
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [mid_aa, mid_ab, mid_ba, mid_bb]
  rw [hR]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro γ _
  apply Finset.sum_congr rfl; intro β _
  congr 1
  rw [charge_minus_plus_sub, charge_plusProj_charge, charge_minusProj_charge,
    plusProj_charge, minusProj_charge]
  have hbb : (chargeConj * minusProj 3) γ β - (chargeConj * plusProj 3) β γ =
      (2 : ℂ) * (chargeConj * minusProj 3) γ β := by
    have ht := congrFun (congrFun charge_plusProj_transpose γ) β
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at ht
    rw [ht]; ring
  rw [hbb]
  simp only [Matrix.neg_apply, mul_neg]
  rw [show -(-(1 / 2 : ℂ) * minusProj 3 γ β) = (1 / 2 : ℂ) * minusProj 3 γ β by ring,
    show -(-(1 / 2 : ℂ) * plusProj 3 β γ) = (1 / 2 : ℂ) * plusProj 3 β γ by ring,
    show -(1 / 2 : ℂ) * ((2 : ℂ) * (chargeConj * minusProj 3) γ β) =
      -(chargeConj * minusProj 3) γ β by ring, neg_smul, sub_eq_add_neg]

lemma heat_bondMat_wrap (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {y : Lattice N} (hy : isHalfSite y)
    (ui vj : Fin 3 → Fin 3 → ℂ)
    (hui : ∀ a c, star (ui a c) = ui a c) (hvj : ∀ b c, star (vj b c) = vj b c)
    {s : ℤˣ} {x x' : Grassmann N} (hx : x ∈ halfSites N) (hx' : x' ∈ halfSites N)
    (hsx : OfParity s x) :
    heat (onSpin (N := N) chargeConj)
        (bondMat (mirrorGluinoSite y) y (-plusProj 3) (-minusProj 3)
          (Matrix.of fun a b => ∑ c : Fin 3, ui a c * vj b c))
        (θ x * x') =
      ∑ c : Fin 3, ∑ ch : Fin 2, ∑ k : Fin 4,
        θ (crossOp y (fun a => ui a c) (aWrap ch k) (bWrap ch k) x) *
          crossOp y (fun b => vj b c) (aWrap ch k) (bWrap ch k) x' := by
  let xP := mirrorGluinoSite y
  have hxy : xP ≠ y := by
    intro h
    have hm := (isHalfSite_mirror_iff P hP hN y).mp
    change isHalfSite xP → ¬ isHalfSite y at hm
    rw [h] at hm
    exact hm hy hy
  let G : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b => ∑ c : Fin 3, ui a c * vj b c
  have hG : ∀ a b, star (G a b) = G a b := fun a b => by
    simp only [G, Matrix.of_apply, star_sum, star_mul, mul_comm, hui, hvj]
  have hSf : ∀ s t, star ((-plusProj 3) t s) = (-plusProj 3) s t := fun s t => by
    simp [plusProj_three_star_entry]
  have hSb : ∀ s t, star ((-minusProj 3) t s) = (-minusProj 3) s t := fun s t => by
    simp [minusProj_three_star_entry]
  have hdiff1 : -plusProj 3 - (-minusProj 3) = minusProj 3 - plusProj 3 := by abel
  have hdiff2 : -minusProj 3 - (-plusProj 3) = -(minusProj 3 - plusProj 3) := by abel
  have hsym : ∀ γ β, (chargeConj * (-minusProj 3 - (-plusProj 3))) β γ =
      -(chargeConj * (-plusProj 3 - (-minusProj 3))) γ β := by
    intro γ β
    rw [hdiff1, hdiff2, Matrix.mul_neg, Matrix.neg_apply, charge_minus_plus_sub]
    have ht := congrFun (congrFun mirrorSpin_transpose γ) β
    simpa using congrArg Neg.neg ht
  rw [heat_bondMat_eval xP y hxy (-plusProj 3) (-minusProj 3) hSf hSb hsym G hG (θ x * x')]
  have hR : (∑ c : Fin 3, ∑ ch : Fin 2, ∑ k : Fin 4,
      θ (crossOp y (fun a => ui a c) (aWrap ch k) (bWrap ch k) x) *
        crossOp y (fun b => vj b c) (aWrap ch k) (bWrap ch k) x') =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
        G a b •
          (((1 / 4 : ℂ) * mirrorSpin γ β) • (gen (xP, γ, a) * gen (y, β, b) * (θ x * x')) +
           (-(1 / 2 : ℂ) * plusProj 3 γ β) • (gen (xP, γ, a) * grassDeriv (y, β, b) (θ x * x')) +
           (-(1 / 2 : ℂ) * minusProj 3 β γ) • (gen (y, β, b) * grassDeriv (xP, γ, a) (θ x * x')) -
           (-(chargeConj * plusProj 3) γ β) •
             grassDeriv (xP, γ, a) (grassDeriv (y, β, b) (θ x * x'))) := by
    have hstep : ∀ c ch k,
        θ (crossOp y (fun a => ui a c) (aWrap ch k) (bWrap ch k) x) *
          crossOp y (fun b => vj b c) (aWrap ch k) (bWrap ch k) x' =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4,
          (ui a c * vj b c) •
            ((((∑ α : Fin 4, mirrorSpin γ α * aWrap ch k α) * aWrap ch k β) •
                (gen (xP, γ, a) * gen (y, β, b) * (θ x * x'))) +
             (((∑ α : Fin 4, mirrorSpin γ α * aWrap ch k α) * bWrap ch k β) •
                (gen (xP, γ, a) * grassDeriv (y, β, b) (θ x * x'))) +
             ((aWrap ch k β * (∑ α : Fin 4, mirrorSpin γ α * bWrap ch k α)) •
                (gen (y, β, b) * grassDeriv (xP, γ, a) (θ x * x'))) -
             (((∑ α : Fin 4, mirrorSpin γ α * bWrap ch k α) * bWrap ch k β) •
                grassDeriv (xP, γ, a) (grassDeriv (y, β, b) (θ x * x')))) := fun c ch k =>
      crossOp_mirror_mul P hP hN hθ hy _ _ (fun a => hui a c) (aWrap ch k) (bWrap ch k)
        (aWrap_real ch k) (bWrap_real ch k) hx hx' hsx
    simp_rw [hstep]
    rw [reorder_cross_sums]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro β _
    simp_rw [← Finset.smul_sum, ← Finset.sum_smul]
    congr 1
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [wrap_aa, wrap_ab, wrap_ba, wrap_bb]
  rw [hR]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro γ _
  apply Finset.sum_congr rfl; intro β _
  congr 1
  rw [hdiff1, charge_minus_plus_sub]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply,
    charge_minusProj_charge, charge_plusProj_charge, minusProj_charge, plusProj_charge]
  have hbb : -((chargeConj * plusProj 3) γ β) - -((chargeConj * minusProj 3) β γ) =
      -(2 : ℂ) * (chargeConj * plusProj 3) γ β := by
    have ht := congrFun (congrFun charge_minusProj_transpose γ) β
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at ht
    rw [ht]; ring
  rw [hbb]
  simp only [neg_neg]
  rw [show -(1 / 2 : ℂ) * (-(2 : ℂ) * (chargeConj * plusProj 3) γ β) =
      (chargeConj * plusProj 3) γ β by ring, neg_smul, sub_neg_eq_add]

end CrossHeatAction

end
end TargetAuxiliaryPositive
