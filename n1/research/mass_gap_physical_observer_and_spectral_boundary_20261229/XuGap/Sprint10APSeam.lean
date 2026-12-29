import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Scalar twist of one of the actual antiperiodic shifts.
The base matrix entries include the seam and arbitrary color transports.
Conjugation by a site phase does not alter any on-site test.
-/

noncomputable section
namespace XuGap.Sprint10
open Complex Real
open scoped Real

def hop (n : ℕ) (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * I / n)

theorem hop_add (n : ℕ) (u v : ℝ) : hop n (u + v) = hop n u * hop n v := by
  simp only [hop, ofReal_add, add_mul, add_div, Complex.exp_add]

theorem hop_cycle {n : ℕ} (hn : 0 < n) (u : ℝ) :
    hop n u ^ n = Complex.exp ((u : ℂ) * I) := by
  unfold hop
  rw [← Complex.exp_nat_mul]
  congr 1
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- AP sign times the actual adjoint eigenvalue around a full turn,
with q equal to either charge or zero. -/
theorem charged_cycle {n : ℕ} (hn : 0 < n) (q α : ℝ) :
    hop n (π + q * α) ^ n = -Complex.exp (((q * α : ℝ) : ℂ) * I) := by
  rw [hop_cycle hn, ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

def phase {n : ℕ} (x : Fin n) : ℂ := hop n (2 * π) ^ x.val

theorem phase_nonzero {n : ℕ} (x : Fin n) : phase x ≠ 0 :=
  pow_ne_zero _ (Complex.exp_ne_zero _)

/-- Both the last bond and ordinary bonds have the same phase ratio. -/
theorem phase_step {n : ℕ} (x y : Fin n)
    (h : y.val = x.val + 1 ∨ (x.val + 1 = n ∧ y.val = 0)) :
    phase y = phase x * hop n (2 * π) := by
  unfold phase
  rcases h with h | ⟨hx, hy⟩
  · rw [h, pow_succ]
  · rw [hy, pow_zero, ← pow_succ, hx, hop_cycle (Nat.zero_le x.val |>.trans_lt x.isLt)]
    simp

variable {ι : Type*} {n : ℕ}
def wraps (x : ι → Fin n) (A B : Matrix ι ι ℂ) : Prop :=
  ∀ i j, phase (x i) * B i j = A i j * phase (x j)

/-- The minus on wrap belongs to the base operator. The scalar insertion
does not move it. No commutation among the color transports is used. -/
def apForward (x : ι → Fin n) (T : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  fun i j => hop n t * (if (x i).val + 1 = n then -T i j else T i j)

theorem forward_wrap (x : ι → Fin n) (T : Matrix ι ι ℂ) (t : ℝ)
    (hs : ∀ i j, T i j ≠ 0 →
      (x j).val = (x i).val + 1 ∨ ((x i).val + 1 = n ∧ (x j).val = 0)) :
    wraps x (apForward x T t) (apForward x T (t + 2 * π)) := by
  intro i j
  unfold apForward
  by_cases h : T i j = 0
  · simp [h]
  · rw [phase_step _ _ (hs i j h), hop_add]
    ring

theorem fixed_wrap (x : ι → Fin n) (A : Matrix ι ι ℂ)
    (hs : ∀ i j, A i j ≠ 0 → x i = x j) : wraps x A A := by
  intro i j
  by_cases h : A i j = 0
  · simp [h]
  · rw [hs i j h, mul_comm]

variable {x : ι → Fin n} {A B C D : Matrix ι ι ℂ}

theorem wraps.add (ha : wraps x A B) (hc : wraps x C D) : wraps x (A+C) (B+D) := by
  intro i j
  simp only [Matrix.add_apply, mul_add, add_mul, ha i j, hc i j]

theorem wraps.smul (ha : wraps x A B) (z : ℂ) : wraps x (z • A) (z • B) := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ha i j, mul_assoc]

theorem phase_unit (y : Fin n) : phase y * star (phase y) = 1 := by
  unfold phase hop
  rw [star_pow, ← mul_pow, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    mul_neg, neg_div, add_neg_cancel, Complex.exp_zero, one_pow]

theorem wraps.adjoint (ha : wraps x A B) : wraps x (star A) (star B) := by
  intro i j
  rw [Matrix.star_apply, Matrix.star_apply]
  have hd := congrArg star (ha j i)
  rw [star_mul, star_mul] at hd
  calc
    _ = phase (x i) * (star (B j i) * star (phase (x j))) * phase (x j) := by
      rw [mul_assoc, mul_assoc (star (B j i)), mul_comm (star (phase (x j))), phase_unit,
        mul_one]
    _ = _ := by rw [hd, ← mul_assoc, phase_unit, one_mul]

variable [Fintype ι]

theorem wraps.mul (ha : wraps x A B) (hc : wraps x C D) :
    wraps x (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ha i k, mul_assoc, hc k j, mul_assoc]

theorem wraps.trace (ha : wraps x A B) : B.trace = A.trace := by
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_cancel₀ (phase_nonzero (x i)) ((ha i i).trans (mul_comm _ _))

theorem inserted_period (x : ι → Fin n) (Q : Matrix ι ι ℂ)
    (hq : ∀ i j, Q i j ≠ 0 → x i = x j) (K : ℝ → Matrix ι ι ℂ)
    (hk : ∀ t, wraps x (K t) (K (t + 2 * π))) :
    Function.Periodic (fun t => (Q * K t).trace.re / 4) (2 * π) := by
  intro t
  simp only [((fixed_wrap x Q hq).mul (hk t)).trace]

end XuGap.Sprint10
#print axioms XuGap.Sprint10.hop_add
#print axioms XuGap.Sprint10.hop_cycle
#print axioms XuGap.Sprint10.charged_cycle
#print axioms XuGap.Sprint10.phase_nonzero
#print axioms XuGap.Sprint10.phase_step
#print axioms XuGap.Sprint10.forward_wrap
#print axioms XuGap.Sprint10.fixed_wrap
#print axioms XuGap.Sprint10.wraps.add
#print axioms XuGap.Sprint10.wraps.smul
#print axioms XuGap.Sprint10.phase_unit
#print axioms XuGap.Sprint10.wraps.adjoint
#print axioms XuGap.Sprint10.wraps.mul
#print axioms XuGap.Sprint10.wraps.trace
#print axioms XuGap.Sprint10.inserted_period
