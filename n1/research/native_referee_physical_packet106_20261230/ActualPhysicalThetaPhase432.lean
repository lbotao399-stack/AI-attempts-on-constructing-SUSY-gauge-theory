import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
noncomputable section
namespace ActualPhysicalThetaPhase432
open scoped ComplexConjugate

def sign (b : Bool) : ℂ := if b then -1 else 1

def phaseBy (b : Bool) (w : ℂ) : ℂ := if b then conj w else w

/-- Original R_o=-R_native before seam relocation; actual retiming
at x=t−1 moves AP minus to the exit by a -1 site sign on upper half.
Creation Θ'_p gives -i conj w, removal gives +i w. -/
def reflectedCoefficient (p : Bool) (w : ℂ) : ℂ :=
  if p then -Complex.I * conj w else Complex.I * w

theorem one_letter_native (p : Bool) (w : ℂ) (hw : w * conj w = 1) :
    reflectedCoefficient p w * phaseBy (!p) w = Complex.I * sign p := by
  cases p
  · simp only [reflectedCoefficient,phaseBy,sign,Bool.false_eq_true,ite_false,
      Bool.not_false,ite_true,mul_one]
    rw [mul_assoc,hw,mul_one]
  · simp only [reflectedCoefficient,phaseBy,sign,ite_true,Bool.not_true,
      Bool.false_eq_true,ite_false,mul_neg,mul_one]
    rw [mul_assoc,mul_comm (conj w),hw,mul_one]

def grade (v : Bool) : List Bool → Bool
  | [] => v
  | _::w => !(grade v w)

def upperPhase (v : Bool) : List Bool → ℂ
  | [] => 1
  | p::w => sign p * sign (grade v w) * upperPhase v w

def thetaPhase : List Bool → ℂ
  | [] => 1
  | p::w => (Complex.I * sign p) * thetaPhase w

theorem sign_sq (p : Bool) : sign p * sign p = 1 := by
  cases p <;> simp [sign]

/-- Actual multiplicative original Θ_p phase times native ordered
upperWord phase. The entering grade v is preserved in the recurrence. -/
theorem combined_phase (v : Bool) (w : List Bool) :
    thetaPhase w * upperPhase v w =
      if grade v w = v then 1 else Complex.I * sign v := by
  induction w with
  | nil => simp [thetaPhase,upperPhase,grade]
  | cons p w ih =>
    simp only [thetaPhase,upperPhase,grade]
    calc
      _ = (Complex.I * sign (grade v w)) *
          (thetaPhase w * upperPhase v w) := by
        have h := sign_sq p
        calc
          _ = (sign p * sign p) * ((Complex.I * sign (grade v w)) *
            (thetaPhase w * upperPhase v w)) := by ring
          _ = _ := by rw [h,one_mul]
      _ = _ := by
        rw [ih]
        have step (v g : Bool) :
            Complex.I * sign g * (if g = v then 1 else Complex.I * sign v) =
              if (!g) = v then 1 else Complex.I * sign v := by
          cases v <;> cases g <;> simp [sign,Complex.I_mul_I]
        exact step v (grade v w)

/-- Actual physical order (ΘF)G: lower G acts first, giving grade v.
For same parity, total final grade is false. The retimed physical
whole-word correction i^v cancels the entire native phase. -/
theorem physical_phase_cancel (v : Bool) (w : List Bool)
    (h : grade v w = false) :
    (if v then Complex.I else 1) *
      (thetaPhase w * upperPhase v w) = 1 := by
  rw [combined_phase,h]
  cases v <;> simp [sign,Complex.I_mul_I]

#print axioms ActualPhysicalThetaPhase432.one_letter_native
#print axioms ActualPhysicalThetaPhase432.sign_sq
#print axioms ActualPhysicalThetaPhase432.combined_phase
#print axioms ActualPhysicalThetaPhase432.physical_phase_cancel
end ActualPhysicalThetaPhase432
