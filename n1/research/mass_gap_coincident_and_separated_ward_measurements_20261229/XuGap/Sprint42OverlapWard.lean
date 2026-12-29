import XuGap.Sprint42CompletedTrace
import XuGap.Sprint42FixedReference
import XuGap.Sprint42RawTraceDeletion

/-!
The finite overlap response with both mass legs expressed in corrected
coordinates. The mixed contraction is the sum of Deletion.cross with
the original ordered pair weights and common normalization.
-/
noncomputable section
namespace XuGap.Sprint42
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- Each leg gets half the direct hit, the actual coefficient derivative
and the opposite of the inserted trace contact times the action multiplier. -/
def leg (x y u : ℂ) (D L : M) : M := D - x • L + (2*y*u) • (1 : M)

def legs (A G : M) : M := Aᵀ * G + G * A

/-- S is the subtracted mass-pair scalar. Omitting the two terms in
legs A S would use the raw matrix on those legs. -/
def diagonalCost (x : ℂ) (A S K J : M) : M := x • K - J + legs A S

theorem leg_expand (x y u : ℂ) (D L G : M) :
    legs (leg x y u D L) G =
    legs D G - x • legs L G + (4*y*u) • G := by
  unfold legs leg
  rw [show 4*y*u = 2*y*u + 2*y*u by ring]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, add_mul, sub_mul, mul_add, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_add, add_smul]
  abel

theorem split_response (x y u m : ℂ) (R G S L K E Z Q D J : M) :
    traceResponse x y m R G S L K E ((4*u) • G + (2*u) • Z) Q D J =
      x • (triple R m S L G G K - m • (G-S)) + x • E + Q +
      (2*y*u) • Z + legs (leg x y u D L) (G-S) +
      diagonalCost x (leg x y u D L) S K J := by
  have hs (A : M) : legs A (G-S) = legs A G - legs A S := by
    unfold legs
    rw [mul_sub, sub_mul]
    abel
  rw [hs, leg_expand]
  unfold diagonalCost traceResponse
  rw [smul_add y, smul_smul, smul_smul,
    show y * (4*u) = 4*y*u by ring, show y * (2*u) = 2*y*u by ring]
  unfold legs
  abel

/-- Inputs on W are the bare action derivative (10)-(11) and the full
four-letter contraction, including its cross array. No value of the
connected common triple or its derivative is used as a hypothesis. -/
theorem corrected_ward {C W S : ℝ → M} {C' J : M} {r : ℝ}
    (hc : IsUnit (C r).det) (c : EntryDeriv C C' r) (s : EntryDeriv S J r)
    (x y u m : ℂ) (R L K E Z Q : M)
    (w : EntryDeriv W (x • (R - m • W r + E) +
      y • ((4*u) • W r + (2*u) • Z) + Q) r) :
    let A := leg x y u ((C r)⁻¹ * C') L
    EntryDeriv (fun t => refPair ((C r)⁻¹ * C t) (W t) (S t))
      (x • (triple R m (S r) L (W r) (W r) K - m • (W r - S r)) + x • E + Q +
       (2*y*u) • Z + legs A (W r - S r) + diagonalCost x A (S r) K J) r := by
  have h := trace_response_exact hc c s x y m R L K E _ Q w
  rw [split_response] at h
  exact h

omit [DecidableEq n] in
theorem corrected_omission_iff (x : ℂ) (A S K J : M) :
    diagonalCost x A S K J = 0 ↔ J = x • K + legs A S := by
  unfold diagonalCost
  rw [show x • K - J + legs A S = x • K + legs A S - J by abel, sub_eq_zero, eq_comm]

/-- A single nonzero pair scalar already distinguishes the two omission
tests when the combined leg acts as identity. -/
theorem missing_pair_witness (x : ℂ) (S K : M) (h : S ≠ 0) :
    diagonalCost x 1 S K (x • K) ≠ 0 := by
  simp only [diagonalCost, sub_self, zero_add, legs, Matrix.transpose_one, one_mul, mul_one]
  intro he
  apply h
  ext i j
  have hentry := congrArg (fun T : M => T i j) he
  change S i j + S i j = 0 at hentry
  rw [← two_mul] at hentry
  exact (mul_eq_zero.mp hentry).resolve_left two_ne_zero

end XuGap.Sprint42

#print axioms XuGap.Sprint42.leg_expand
#print axioms XuGap.Sprint42.split_response
#print axioms XuGap.Sprint42.corrected_ward
#print axioms XuGap.Sprint42.corrected_omission_iff
#print axioms XuGap.Sprint42.missing_pair_witness
