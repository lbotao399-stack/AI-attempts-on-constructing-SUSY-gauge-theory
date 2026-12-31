import ActualHeatHalfWord432

/-! Physical reflection coefficient of the whole half word, including
the extra odd parity factor i, cancels the literal native Klein phase
in a surviving diagonal read. No commuting of actual letters. -/
noncomputable section
namespace ActualHeatHalfWord432
open Complex
variable {Q : Type}

def physicalParity : List (Bool × Mat Q) → Bool
  | [] => false
  | _::w => !physicalParity w

def physicalLetterPhase (w : List (Bool × Mat Q)) : ℂ :=
  (w.map fun u => I * sign u.1).prod

def physicalReflectionPhase (w : List (Bool × Mat Q)) : ℂ :=
  (if physicalParity w then I else 1) * physicalLetterPhase w

theorem physical_grade_sign (v : Bool) (w : List (Bool × Mat Q)) :
    sign (wordGrade v w)=sign v*sign (physicalParity w) := by
  induction w with
  | nil => simp [wordGrade,physicalParity,sign]
  | cons q w ih =>
    simp only [wordGrade,physicalParity,sign_flip,ih,mul_neg]

set_option maxHeartbeats 2000000 in
theorem physical_reflect_cons (q : Bool × Mat Q) (w : List (Bool × Mat Q)) :
    physicalReflectionPhase (q::w) =
      -(sign q.1 * sign (physicalParity w)) * physicalReflectionPhase w := by
  unfold physicalReflectionPhase physicalLetterPhase
  simp only [physicalParity,List.map_cons,List.prod_cons]
  have aux (b c : Bool) (z : ℂ) :
      (if !b then I else 1) * (I * sign c * z) =
        -(sign c * sign b) * ((if b then I else 1) * z) := by
    cases b <;> cases c <;> simp [sign] <;> ring_nf <;> simp [I_sq]
  exact aux (physicalParity w) q.1
    ((List.map (fun u : Bool × Mat Q => (I : ℂ) * sign u.1) w).prod)

theorem physical_native_phase (v : Bool) (w : List (Bool × Mat Q)) :
    physicalReflectionPhase w * wordPhase v w = (-sign v)^w.length := by
  induction w with
  | nil => simp [physicalReflectionPhase,physicalParity,physicalLetterPhase,wordPhase]
  | cons q w ih =>
    rw [physical_reflect_cons,wordPhase,physical_grade_sign,List.length_cons,pow_succ]
    have hs : sign q.1 * sign q.1=1 := by cases q.1 <;> simp [sign]
    have hp : sign (physicalParity w)*sign (physicalParity w)=1 := by
      cases physicalParity w <;> simp [sign]
    calc
      _ = (-sign v)*(sign q.1*sign q.1)*
          (sign (physicalParity w)*sign (physicalParity w))*
          (physicalReflectionPhase w*wordPhase v w) := by ring
      _ = _ := by rw [hs,hp,ih]; ring

theorem parity_false_sign_power (w : List (Bool × Mat Q)) :
    (-1:ℂ)^w.length = sign (physicalParity w) := by
  induction w with
  | nil => simp [physicalParity,sign]
  | cons q w ih => rw [physicalParity,sign_flip,List.length_cons,pow_succ,ih]; ring

/-- Exact cancellation when the total resulting grade is zero, including
all odd original words. -/
theorem physical_phase_survives (v : Bool) (w : List (Bool × Mat Q))
    (h : v=physicalParity w) :
    physicalReflectionPhase w * wordPhase v w=1 := by
  rw [physical_native_phase]
  cases v
  · simp only [sign]
    have hh := parity_false_sign_power w
    rw [← h,sign] at hh
    exact hh
  · simp [sign]

end ActualHeatHalfWord432
#print axioms ActualHeatHalfWord432.physical_native_phase
#print axioms ActualHeatHalfWord432.physical_phase_survives
