import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
noncomputable section
namespace ActualHeatHalfWord432
open scoped Matrix ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]
abbrev Mat (Q : Type) := Matrix Q Q ℂ

def sign (b : Bool) : ℂ := if b then -1 else 1

def left (K a : Mat Q) : Mat Q := (-Complex.I : ℂ) • (K * a)

def right (K a : Mat Q) (p : Bool) (M : Mat Q) : Mat Q :=
  (sign p * (-Complex.I)) • (K * M * aᴴ)

def Grade (K M : Mat Q) (v : Bool) : Prop :=
  K * M = sign v • (M * K)

omit [DecidableEq Q] in
theorem left_adjoint (K a : Mat Q) (hK : Kᴴ = K)
    (ha : aᴴ * K = -(K * aᴴ)) :
    (left K a)ᴴ = (-Complex.I : ℂ) • (K * aᴴ) := by
  rw [left, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hK, ha]
  simp

theorem right_eq (K a M : Mat Q) (p v : Bool) (hK : Kᴴ = K)
    (ha : aᴴ * K = -(K * aᴴ)) (hv : Grade K M v) :
    right K a p M = (sign p * sign v) • (M * (left K a)ᴴ) := by
  rw [right, hv, left_adjoint K a hK ha, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  ring

theorem grade_mul_odd (K M A : Mat Q) (v : Bool) (hv : Grade K M v)
    (ha : K * A = -(A * K)) : Grade K (M * A) (!v) := by
  unfold Grade at *
  rw [← Matrix.mul_assoc, hv, smul_mul_assoc, Matrix.mul_assoc, ha,
    mul_neg, smul_neg, ← Matrix.mul_assoc]
  cases v <;> simp [sign]

theorem grade_smul (K M : Mat Q) (v : Bool) (c : ℂ) (h : Grade K M v) :
    Grade K (c • M) v := by
  unfold Grade at *
  rw [mul_smul_comm, smul_mul_assoc, h, smul_smul, smul_smul, mul_comm c]

theorem sign_flip (v : Bool) : sign (!v) = -sign v := by
  cases v <;> simp [sign]

/-- Native right word: letters in the actual written order, rightmost
acts first. The phase is the recursive graded sign, never a CAR
reordering and valid also on repeated slots. -/
def upperWord (K : Mat Q) : List (Bool × Mat Q) → Mat Q → Mat Q
  | [], M => M
  | (p,a)::w, M => right K a p (upperWord K w M)

def lowerWord (K : Mat Q) : List (Bool × Mat Q) → Mat Q
  | [] => 1
  | (_,a)::w => left K a * lowerWord K w

def wordGrade : Bool → List (Bool × Mat Q) → Bool
  | v, [] => v
  | v, _::w => !(wordGrade v w)

def wordPhase : Bool → List (Bool × Mat Q) → ℂ
  | _, [] => 1
  | v, (p,_)::w => sign p * sign (wordGrade v w) * wordPhase v w

theorem lower_adjoint_odd (K a : Mat Q) (hK : Kᴴ = K)
    (ha : aᴴ * K = -(K * aᴴ)) (hKK : K*K = 1) :
    K * (left K a)ᴴ = -((left K a)ᴴ * K) := by
  rw [left_adjoint K a hK ha, mul_smul_comm, smul_mul_assoc,
    ← Matrix.mul_assoc, hKK, one_mul, Matrix.mul_assoc K, ha,
    mul_neg, ← Matrix.mul_assoc, hKK, one_mul, smul_neg, neg_neg]

theorem upper_grade (K : Mat Q) (w : List (Bool × Mat Q)) (M : Mat Q)
    (v : Bool) (hK : Kᴴ = K) (hKK : K*K = 1)
    (ha : ∀ q ∈ w, q.2ᴴ * K = -(K * q.2ᴴ))
    (hM : Grade K M v) : Grade K (upperWord K w M) (wordGrade v w) := by
  induction w with
  | nil => exact hM
  | cons q w ih =>
    have hw := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
    have hq := ha q (List.mem_cons_self)
    simp only [upperWord,wordGrade]
    rw [right_eq K q.2 _ q.1 _ hK hq hw]
    apply grade_smul
    exact grade_mul_odd K _ _ _ hw (lower_adjoint_odd K q.2 hK hq hKK)

theorem whole_upper_pair (K : Mat Q) (w : List (Bool × Mat Q)) (M : Mat Q)
    (v : Bool) (hK : Kᴴ = K) (hKK : K*K = 1)
    (ha : ∀ q ∈ w, q.2ᴴ * K = -(K * q.2ᴴ))
    (hM : Grade K M v) :
    upperWord K w M = wordPhase v w • (M * (lowerWord K w)ᴴ) := by
  induction w with
  | nil => simp [upperWord,wordPhase,lowerWord]
  | cons q w ih =>
    have htail : ∀ z ∈ w, z.2ᴴ * K = -(K * z.2ᴴ) :=
      fun z hz => ha z (List.mem_cons_of_mem _ hz)
    have hh := ha q List.mem_cons_self
    have hw := upper_grade K w M v hK hKK htail hM
    simp only [upperWord,wordPhase,lowerWord]
    rw [right_eq K q.2 _ q.1 _ hK hh hw,ih htail,
        smul_mul_assoc,smul_smul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

#print axioms ActualHeatHalfWord432.left_adjoint
#print axioms ActualHeatHalfWord432.right_eq
#print axioms ActualHeatHalfWord432.grade_mul_odd
#print axioms ActualHeatHalfWord432.grade_smul
#print axioms ActualHeatHalfWord432.sign_flip
#print axioms ActualHeatHalfWord432.lower_adjoint_odd
#print axioms ActualHeatHalfWord432.upper_grade
#print axioms ActualHeatHalfWord432.whole_upper_pair
end ActualHeatHalfWord432
