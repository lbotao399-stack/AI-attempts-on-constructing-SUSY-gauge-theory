import XuGap.LineMass
import XuGap.PairDressing

/-!
# Local mass insertions and their contact terms

At unit local mass put back the charge on the marked line. Varying
the mass on two distinct lines gives an exact quadratic. Its mixed
coefficient subtracts both single contacts and restores the vacuum.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem dressPairs_line (D : CBlock (FullSlot n)) (p : MajoranaPairs n) (s : ℝ) :
    chargeForm n * dressPairs D (pairStretch p s) =
      scaledPair p s (chargeForm n * D) + (1-s^2 : ℝ) • lineCharge p := by
  rw [← pairStretch_charge, dressPairs, scaledPair, ← mul_assoc _ (chargeForm n) D,
    pairDiag_charge, mul_add, mul_one, mul_sub, mul_one, sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

theorem dressedPf_line (D : CBlock (FullSlot n)) (p : MajoranaPairs n) (s : ℝ) :
    dressedPf D (pairStretch p s) = (s : ℂ)^2 * chargePf D +
      (1-(s : ℂ)^2) * dressedPf D (pairStretch p 0) := by
  rw [dressedPf, dressedPf, chargePf, chargePf, chargePf, dressPairs_line, mark_pair_pf,
    dressPairs_line]
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, one_smul]

theorem dressedPf_step (D : CBlock (FullSlot n)) (r : MajoranaPairs n → ℝ)
    (p : MajoranaPairs n) (s : ℝ) :
    dressedPf D (r * pairStretch p s) = (s : ℂ)^2 * dressedPf D r +
      (1-(s : ℂ)^2) * dressedPf D (r * pairStretch p 0) := by
  have h := dressedPf_line (dressPairs D r) p s
  simp only [dressedPf, dressPairs_twice] at h
  exact h

def singleRawPf (D : CBlock (FullSlot n)) (p : MajoranaPairs n) : ℂ :=
  dressedPf D (pairStretch p 0)

def doubleRawPf (D : CBlock (FullSlot n)) (p q : MajoranaPairs n) : ℂ :=
  dressedPf D (pairStretch p 0 * pairStretch q 0)

def linearPairPf (D : CBlock (FullSlot n)) (p q : MajoranaPairs n) : ℂ :=
  singleRawPf D p + singleRawPf D q - 2 * chargePf D

def centeredPairPf (D : CBlock (FullSlot n)) (p q : MajoranaPairs n) : ℂ :=
  doubleRawPf D p q - singleRawPf D p - singleRawPf D q + chargePf D

def bothStretch (p q : MajoranaPairs n) (t : ℝ) :=
  pairStretch p (Real.sqrt (1-t)) * pairStretch q (Real.sqrt (1-t))

theorem dressedPf_quadratic (D : CBlock (FullSlot n)) (p q : MajoranaPairs n)
    {t : ℝ} (ht : t ≤ 1) :
    dressedPf D (bothStretch p q t) =
      chargePf D + (t : ℂ) * linearPairPf D p q + (t : ℂ)^2 * centeredPairPf D p q := by
  let s := Real.sqrt (1-t)
  have he : (s : ℂ)^2 = 1 - (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr ht), Complex.ofReal_sub,
      Complex.ofReal_one]
  change dressedPf D (pairStretch p s * pairStretch q s) = _
  rw [dressedPf_step, dressedPf_line, mul_comm (pairStretch p s), dressedPf_step,
    mul_comm (pairStretch q 0), he, linearPairPf, centeredPairPf, singleRawPf,
    singleRawPf, doubleRawPf]
  ring

omit [NeZero n] in
theorem bothStretch_bound (p q : MajoranaPairs n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a : MajoranaPairs n) : |bothStretch p q t a| ≤ 1 := by
  have hb (m : MajoranaPairs n) : |pairStretch m (Real.sqrt (1-t)) a| ≤ 1 := by
    unfold pairStretch
    split
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (sub_le_self _ ht.1)
    · rw [abs_one]
  rw [bothStretch, Pi.mul_apply, abs_mul]
  exact mul_le_one₀ (hb p) (abs_nonneg _) (hb q)

omit [NeZero n] in
theorem bothStretch_loss {p q : MajoranaPairs n} (hpq : p ≠ q) {t : ℝ} (ht : t ≤ 1) :
    1 - bothStretch p q t * bothStretch p q t = t • (pairBit p + pairBit q) := by
  funext a
  by_cases ha : a = p
  · subst a
    simp [bothStretch, pairStretch, pairBit, hpq, Real.mul_self_sqrt (sub_nonneg.mpr ht)]
  · by_cases hb : a = q
    · subst a
      simp [bothStretch, pairStretch, pairBit, ha, Real.mul_self_sqrt (sub_nonneg.mpr ht)]
    · simp [bothStretch, pairStretch, pairBit, ha, hb]

end XuGap

#print axioms XuGap.dressPairs_line
#print axioms XuGap.dressedPf_line
#print axioms XuGap.dressedPf_step
#print axioms XuGap.dressedPf_quadratic
#print axioms XuGap.bothStretch_bound
#print axioms XuGap.bothStretch_loss
