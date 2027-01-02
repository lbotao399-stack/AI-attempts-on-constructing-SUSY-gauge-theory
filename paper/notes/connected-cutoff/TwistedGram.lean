import SourceKernel
import Paper.Invariance

/-! # The Gram matrix at conjugate chiral masses

The two chiralities carry conjugate phases. Neither the overlap nor
the twisted operator needs to be inverted. -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open Matrix
noncomputable section
section Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem twisted_gram (D G R : Matrix ι ι ℂ) (a b : ℂ) (m : ℝ)
    (hd : D + star D = (2:ℝ) • (star D * D))
    (hg : star D * G = G * D)
    (hr : R = a • 1 + b • G) (hs : star R = a • 1 - b • G)
    (hm : star R * R = m^2 • (1 : Matrix ι ι ℂ)) :
    star (D + R * (1-D)) * (D + R * (1-D)) =
      m^2 • (1 : Matrix ι ι ℂ) + (1-m^2) • (star D * D) := by
  have hx : star D * (1-D) + star (1-D) * D = 0 := by
    rw [star_sub,star_one,mul_sub,mul_one,sub_mul,one_mul]
    calc
      _ = D + star D - (star D * D + star D * D) := by abel
      _ = 0 := by rw [hd,two_smul ℝ,sub_self]
  have hy : star D * (G * (1-D)) - star (1-D) * (G * D) = 0 := by
    calc
      _ = star D * G - G * D := by rw [star_sub,star_one]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr hg
  have hcross : star D * (R * (1-D)) + star (1-D) * (star R * D) = 0 := by
    calc
      _ = a • (star D * (1-D) + star (1-D) * D) +
          b • (star D * (G * (1-D)) - star (1-D) * (G * D)) := by
        rw [hs,hr]
        simp only [add_mul,sub_mul,smul_mul_assoc,one_mul,mul_add,mul_sub,mul_smul_comm]
        module
      _ = 0 := by rw [hx,hy,smul_zero,smul_zero,add_zero]
  have hcomp : star (1-D) * (1-D) = 1 - star D * D := by
    calc
      _ = 1 - (D + star D) + star D * D := by rw [star_sub,star_one]; noncomm_ring
      _ = 1 - star D * D := by rw [hd,two_smul ℝ]; abel
  calc
    _ = star D * D + star (1-D) * (star R * R) * (1-D) +
          (star D * (R * (1-D)) + star (1-D) * (star R * D)) := by
      rw [star_add,star_mul]
      noncomm_ring
    _ = _ := by
      rw [hcross,add_zero,hm,mul_smul_comm,mul_one,smul_mul_assoc,hcomp]
      module

theorem twisted_gram_shift (D R T : Matrix ι ι ℂ) (c : ℝ)
    (ht : (1-R) * T = R)
    (hc : star (1-R) * (1-R) = c^2 • (1 : Matrix ι ι ℂ)) :
    c^2 • (star (D+T) * (D+T)) = star (D+R*(1-D)) * (D+R*(1-D)) := by
  have he : (1-R) * (D+T) = D + R * (1-D) := by
    rw [mul_add,ht]
    noncomm_ring
  calc
    _ = star (D+T) * (star (1-R) * (1-R)) * (D+T) := by
      rw [hc,mul_smul_comm,mul_one,smul_mul_assoc]
    _ = _ := by rw [← he,star_mul]; simp only [mul_assoc]

end Algebra

/-- The value on the spin pair (0,1) is z and that on (3,2) is its conjugate. -/
def twistedPhase (N : ℕ+) (z : ℂ) : FieldOp N :=
  diagonal fun p => if p.2.1.val < 2 then z else star z

theorem twistedPhase_pairs (N : ℕ+) (z : ℂ) :
    twistedPhase N z =
      diagonal fun p => if ((pairs N).symm p).1.2.2 then z else star z := by
  unfold twistedPhase
  apply congrArg diagonal
  funext p
  obtain ⟨⟨⟨x,a,u⟩,v⟩,rfl⟩ := (pairs N).surjective p
  rw [Equiv.symm_apply_apply]
  cases u <;> cases v <;> rfl

theorem twistedPhase_split (N : ℕ+) (z : ℂ) :
    twistedPhase N z = ((z + star z)/2) • 1 +
      ((z - star z)/2) • onSpin gammaFive := by
  rw [five_diagonal]
  ext p q
  by_cases e : p = q
  · subst q
    by_cases h : p.2.1.val ≤ 1 <;> simp [twistedPhase,chirality,h] <;> ring
  · simp [twistedPhase,e]

theorem twistedPhase_star (N : ℕ+) (z : ℂ) :
    star (twistedPhase N z) = twistedPhase N (star z) := by
  ext p q
  rw [Matrix.star_apply]
  by_cases e : p = q
  · subst q
    by_cases h : p.2.1.val ≤ 1 <;> simp [twistedPhase,h]
  · simp [twistedPhase,e,Ne.symm e]

theorem twistedPhase_mul (N : ℕ+) (z w : ℂ) :
    twistedPhase N z * twistedPhase N w = twistedPhase N (z*w) := by
  unfold twistedPhase
  rw [diagonal_mul_diagonal]
  apply congrArg diagonal
  funext p
  by_cases h : p.2.1.val < 2 <;> simp [h,star_mul,mul_comm]

theorem twistedPhase_one_sub (N : ℕ+) (z : ℂ) :
    1 - twistedPhase N z = twistedPhase N (1-z) := by
  ext p q
  by_cases e : p = q
  · subst q
    by_cases h : p.2.1.val ≤ 1 <;> simp [twistedPhase,h]
  · simp [twistedPhase,e]

theorem twistedPhase_gram (N : ℕ+) (z : ℂ) :
    star (twistedPhase N z) * twistedPhase N z = ‖z‖^2 • (1 : FieldOp N) := by
  have he : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [twistedPhase_star,twistedPhase_mul,he,← Complex.coe_smul]
  ext p q
  by_cases e : p = q
  · subst q
    simp [twistedPhase]
  · simp [twistedPhase,e]

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)

theorem twistedPhase_charge_skew (N : ℕ+) (z : ℂ) :
    (onSpin chargeConj * twistedPhase N z)ᵀ = -(onSpin chargeConj * twistedPhase N z) := by
  have ht : (twistedPhase N z)ᵀ = twistedPhase N z := by
    rw [twistedPhase,diagonal_transpose]
  rw [transpose_mul,ht,charge_transpose,mul_neg,twistedPhase_split]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,five_comm]

include h in
theorem twisted_shift_skew (z : ℂ) :
    (onSpin chargeConj * (overlap cut U + twistedPhase N z))ᵀ =
      -(onSpin chargeConj * (overlap cut U + twistedPhase N z)) := by
  rw [mul_add,transpose_add,charge_overlap cut U h,twistedPhase_charge_skew,neg_add]

include h in
theorem twisted_mass_gram (z : ℂ) {m : ℝ} (hm : ‖z‖ = m) :
    star (overlap cut U + twistedPhase N z * (1-overlap cut U)) *
      (overlap cut U + twistedPhase N z * (1-overlap cut U)) =
        star (massive cut U m) * massive cut U m := by
  have hg : star (overlap cut U) * onSpin gammaFive = onSpin gammaFive * overlap cut U := by
    have h0 : (-(onSpin gammaFive * overlap cut U)).IsHermitian := by
      rw [lower_eq]
      exact (generator_hermitian cut U h).sub five_hermitian
    have h5 : star (onSpin (N:=N) gammaFive) = onSpin gammaFive := five_hermitian
    change star (-(onSpin gammaFive * overlap cut U)) = _ at h0
    rw [star_neg,star_mul,h5] at h0
    exact neg_injective h0
  rw [massive_gram cut U h]
  refine twisted_gram (overlap cut U) (onSpin gammaFive) (twistedPhase N z)
    ((z + star z)/2) ((z - star z)/2) m (source_overlap_relation cut U h) hg
    (twistedPhase_split N z) ?_ ?_
  · rw [twistedPhase_star,twistedPhase_split,star_star,add_comm (star z) z,
      show (star z - z)/2 = -((z - star z)/2) by ring,neg_smul,← sub_eq_add_neg]
  · rw [twistedPhase_gram,hm]

include h in
theorem twisted_shift_gram (z : ℂ) {m : ℝ} (hm : ‖z‖ = m) (hz : z ≠ 1) :
    ‖1-z‖^2 • (star (overlap cut U + twistedPhase N (z/(1-z))) *
      (overlap cut U + twistedPhase N (z/(1-z)))) =
        star (massive cut U m) * massive cut U m := by
  refine (twisted_gram_shift (overlap cut U) (twistedPhase N z)
    (twistedPhase N (z/(1-z))) ‖1-z‖ ?_ ?_).trans
    (twisted_mass_gram cut U h z hm)
  · rw [twistedPhase_one_sub,twistedPhase_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hz.symm)]
  · rw [twistedPhase_one_sub,twistedPhase_gram]

end
end Paper.Occupied
