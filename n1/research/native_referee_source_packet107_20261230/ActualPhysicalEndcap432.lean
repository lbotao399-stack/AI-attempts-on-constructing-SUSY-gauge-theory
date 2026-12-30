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

/-- Retimed physical Θ_p, after moving the AP minus from the
old middle cut to the native exit by a negative upper site sign. -/
def physicalThetaPhase : List (Bool × Mat Q) → ℂ
  | [] => 1
  | (p,_)::w => (Complex.I * sign p) * physicalThetaPhase w

theorem sign_sq (p : Bool) : sign p * sign p = 1 := by
  cases p <;> simp [sign]

omit [Fintype Q] [DecidableEq Q] in
theorem combined_physical_phase (v : Bool) (w : List (Bool × Mat Q)) :
    physicalThetaPhase w * wordPhase v w =
      if wordGrade v w = v then 1 else Complex.I * sign v := by
  induction w with
  | nil => simp [physicalThetaPhase,wordPhase,wordGrade]
  | cons q w ih =>
    simp only [physicalThetaPhase,wordPhase,wordGrade]
    calc
      _ = (Complex.I * sign (wordGrade v w)) *
          (physicalThetaPhase w * wordPhase v w) := by
        have h := sign_sq q.1
        calc
          _ = (sign q.1 * sign q.1) * ((Complex.I * sign (wordGrade v w)) *
            (physicalThetaPhase w * wordPhase v w)) := by ring
          _ = _ := by rw [h,one_mul]
      _ = _ := by
        rw [ih]
        have step (v g : Bool) :
            Complex.I * sign g * (if g = v then 1 else Complex.I * sign v) =
              if (!g) = v then 1 else Complex.I * sign v := by
          cases v <;> cases g <;> simp [sign,Complex.I_mul_I]
        exact step v (wordGrade v w)

omit [Fintype Q] [DecidableEq Q] in
theorem corrected_phase_cancel (v : Bool) (w : List (Bool × Mat Q))
    (h : wordGrade v w = false) :
    (if v then Complex.I else 1) *
      (physicalThetaPhase w * wordPhase v w) = 1 := by
  rw [combined_physical_phase,h]
  cases v <;> simp [sign,Complex.I_mul_I]

theorem lower_odd (K a : Mat Q) (hKK : K*K=1)
    (ha : a*K=-(K*a)) : K*left K a=-(left K a*K) := by
  rw [left,mul_smul_comm,smul_mul_assoc,← Matrix.mul_assoc,hKK,one_mul,
    Matrix.mul_assoc K,ha,mul_neg,← Matrix.mul_assoc,hKK,one_mul,smul_neg,neg_neg]

theorem grade_left_odd (K M A : Mat Q) (v : Bool)
    (hv : Grade K M v) (ha : K*A=-(A*K)) : Grade K (A*M) (!v) := by
  unfold Grade at *
  rw [← Matrix.mul_assoc,ha,neg_mul,Matrix.mul_assoc,hv,mul_smul_comm,
    ← Matrix.mul_assoc]
  cases v <;> simp [sign]

theorem lower_grade (K : Mat Q) (w : List (Bool × Mat Q)) (M : Mat Q)
    (v : Bool) (hKK : K*K=1) (ha : ∀ q ∈ w, q.2*K=-(K*q.2))
    (hM : Grade K M v) : Grade K (lowerWord K w*M) (wordGrade v w) := by
  induction w with
  | nil => simpa [lowerWord,wordGrade] using hM
  | cons q w ih =>
    have hw := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
    simp only [lowerWord,wordGrade,Matrix.mul_assoc]
    exact grade_left_odd K _ _ _ hw (lower_odd K q.2 hKK (ha q List.mem_cons_self))

/-- Actual physical ordered (ΘF)G, not lower-after-upper. The
lower word acts first on the even heat output. Same parity means
final total grade false; the AP seam and graded factors then cancel. -/
theorem physical_endcap (K : Mat Q) (F G : List (Bool × Mat Q)) (M : Mat Q)
    (hK : Kᴴ=K) (hKK : K*K=1) (haF : ∀ q ∈ F, q.2ᴴ*K=-(K*q.2ᴴ))
    (haG : ∀ q ∈ G, q.2*K=-(K*q.2))
    (hM : Grade K M false)
    (hpar : wordGrade (wordGrade false G) F = false) :
    ((if wordGrade false G then Complex.I else 1) * physicalThetaPhase F) •
      upperWord K F (lowerWord K G*M) =
      lowerWord K G*M*(lowerWord K F)ᴴ := by
  have hg := lower_grade K G M false hKK haG hM
  rw [whole_upper_pair K F _ _ hK hKK haF hg,smul_smul,mul_assoc,
    corrected_phase_cancel _ _ hpar,one_smul]

#print axioms ActualHeatHalfWord432.combined_physical_phase
#print axioms ActualHeatHalfWord432.corrected_phase_cancel
#print axioms ActualHeatHalfWord432.lower_odd
#print axioms ActualHeatHalfWord432.grade_left_odd
#print axioms ActualHeatHalfWord432.lower_grade
#print axioms ActualHeatHalfWord432.physical_endcap
end ActualHeatHalfWord432
