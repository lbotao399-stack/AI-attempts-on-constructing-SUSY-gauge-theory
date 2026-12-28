import XuGap.PfaffianSign
import XuGap.PfaffianSquare

/-!
# The oriented charge polynomial on the closed operator ball

The hypotheses are algebraic with one norm inequality. They permit
nonconstant pair masses and singular endpoints, without any constraint
on how the link variables enter.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

def chargePf (D : CBlock (FullSlot n)) := orientedPf (chargeForm n * D)

theorem orientedPf_square_full (A : CBlock (FullSlot n)) (ha : Aᵀ = -A) :
    orientedPf A ^ 2 = A.det := by
  rw [orientedPf, orderedPf_square, det_submatrix_equiv_self]
  rw [transpose_submatrix, ha]
  rfl

theorem chargeForm_det_one (hn : Even n) : (chargeForm n).det = 1 := by
  rw [← orientedPf_square_full _ chargeForm_transpose, orientedPf_charge_even hn, one_pow]

theorem chargePf_one (hn : Even n) : chargePf (1 : CBlock (FullSlot n)) = 1 := by
  rw [chargePf, mul_one, orientedPf_charge_even hn]

theorem chargePf_continuous : Continuous (chargePf (n := n)) :=
  orientedPf_continuous.comp (continuous_const.mul continuous_id)

theorem chargePf_square (hn : Even n) (hc : Dᵀ * chargeForm n = chargeForm n * D) :
    chargePf D ^ 2 = D.det := by
  rw [chargePf, orientedPf_square_full, det_mul, chargeForm_det_one hn, one_mul]
  rw [transpose_mul, chargeForm_transpose, mul_neg, hc]

theorem chargePf_real (hr : respectsJ (spinReal n) D) :
    ((chargePf D).re : ℂ) = chargePf D := by
  have hb : barBlock (chargeForm n * D) = (spinReal n)ᵀ * (chargeForm n * D) * spinReal n := by
    unfold respectsJ at hr
    rw [barBlock_mul, chargeForm_bar, spinReal_transpose, neg_mul, neg_mul, mul_assoc,
      mul_assoc, hr, ← mul_assoc (chargeForm n), ← chargeForm_commute,
      ← mul_assoc (spinReal n), ← mul_assoc (spinReal n), spinReal_square,
      neg_mul, one_mul, neg_mul, neg_neg]
  apply Complex.conj_eq_iff_re.mp
  rw [chargePf, orientedPf_conj, hb, orientedPf_congruence, spinReal_det, mul_one]

theorem chargePf_nonneg (hn : Even n) (hc : Dᵀ * chargeForm n = chargeForm n * D)
    (hr : respectsJ (spinReal n) D) (hb : ‖D-1‖ ≤ 1) : 0 ≤ (chargePf D).re := by
  let A := fun s : ℝ => (1 : CBlock (FullSlot n)) + s • (D-1)
  have h₀ : A 0 = 1 := by simp [A]
  have h₁ : A 1 = D := by simp [A]
  have hac (s : ℝ) : (A s)ᵀ * chargeForm n = chargeForm n * A s := by
    simp only [A, transpose_add, transpose_one, transpose_smul, transpose_sub,
      add_mul, one_mul, Algebra.smul_mul_assoc, sub_mul, hc, mul_add, mul_one,
      Algebra.mul_smul_comm, mul_sub]
  have har (s : ℝ) : respectsJ (spinReal n) (A s) :=
    (respectsJ.one _).add ((hr.sub (respectsJ.one _)).scale _)
  have hf : Continuous (fun s => (chargePf (A s)).re) :=
    Complex.continuous_re.comp (chargePf_continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  by_contra! hneg
  have hz : (0 : ℝ) ∈ Set.Icc (chargePf (A 1)).re (chargePf (A 0)).re := by
    rw [h₀, h₁, chargePf_one hn, Complex.one_re]
    exact ⟨hneg.le,zero_le_one⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn hz
  change (chargePf (A t)).re = 0 at he
  have ht' : t < 1 := ht.2.lt_of_ne fun e => by
    rw [e, h₁] at he
    exact hneg.ne he
  have ha : ‖A t - 1‖ < 1 := by
    rw [show A t - 1 = t • (D-1) by simp [A], norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 hb).trans_lt ht'
  obtain ⟨R,hR,h,_⟩ := charge_congruence_root ha (hac t)
  have hd : (A t).det ≠ 0 := by rw [← h, det_mul]; exact mul_ne_zero hR hR
  apply hd
  rw [← chargePf_square hn (hac t), ← chargePf_real (har t), he]
  norm_num

end XuGap

#print axioms XuGap.orientedPf_square_full
#print axioms XuGap.chargeForm_det_one
#print axioms XuGap.chargePf_one
#print axioms XuGap.chargePf_continuous
#print axioms XuGap.chargePf_square
#print axioms XuGap.chargePf_real
#print axioms XuGap.chargePf_nonneg
