import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace T11FiniteChargeCore
open Complex

/-- The index phase in the quarter-turn is exactly one at every index 4k. -/
theorem quarter_phase (k : ℤ) :
    Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ) * (4 * (k : ℂ))) = 1 := by
  rw [show I * ((Real.pi / 2 : ℝ) : ℂ) * (4 * (k : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- True = creation, false = removal, in the occupied representation. -/
def charge : List Bool → ℤ
  | [] => 0
  | b :: w => (if b then 1 else -1) + charge w

def neutral (w : List Bool) : Prop := (4 : ℤ) ∣ charge w

@[simp] theorem charge_append (u v : List Bool) : charge (u ++ v) = charge u + charge v := by
  induction u with
  | nil => simp [charge]
  | cons b u ih => simp [charge, ih, add_assoc]

theorem neutral_append {u v : List Bool} (hu : neutral u) (hv : neutral v) :
    neutral (u ++ v) := by
  unfold neutral at *
  rw [charge_append]
  exact dvd_add hu hv

/-- A genuine particle-hole contraction deletes opposite types, wherever they occur. -/
theorem charge_contract (u v w : List Bool) (b : Bool) :
    charge (u ++ (b :: v) ++ (!b :: w)) = charge (u ++ v ++ w) := by
  cases b <;> simp [charge] <;> ring

theorem neutral_contract {u v w : List Bool} {b : Bool}
    (h : neutral (u ++ (b :: v) ++ (!b :: w))) : neutral (u ++ v ++ w) := by
  unfold neutral at *
  rw [charge_contract] at h
  exact h

/-- Both same-type quadratic mass words have charge ±2, never zero modulo four. -/
theorem mass_word_not_neutral (b : Bool) : ¬ neutral [b,b] := by
  cases b <;> decide

/-- A finite coefficient word generated from neutral words by the actual algebraic
operations of multiplication, opposite-type contraction, and charge-preserving
relabeling/reordering remains neutral. A link to the actual RG generators is needed. -/
inductive Legal (base : List (List Bool)) : List Bool → Prop where
  | input {w} : w ∈ base → Legal base w
  | empty : Legal base []
  | product {u v} : Legal base u → Legal base v → Legal base (u ++ v)
  | contraction {u v w b} : Legal base (u ++ (b :: v) ++ (!b :: w)) → Legal base (u ++ v ++ w)
  | reindex {u v} : charge u = charge v → Legal base u → Legal base v

theorem legal_neutral {base : List (List Bool)} (hb : ∀ w ∈ base, neutral w)
    {w : List Bool} (hw : Legal base w) : neutral w := by
  induction hw with
  | input h => exact hb _ h
  | empty => simp [neutral,charge]
  | product _ _ hu hv => exact neutral_append hu hv
  | contraction _ h => exact neutral_contract h
  | reindex h _ hn => unfold neutral at *; rwa [← h]

theorem legal_no_mass {base : List (List Bool)} (hb : ∀ w ∈ base, neutral w)
    (b : Bool) : ¬ Legal base [b,b] := fun h => mass_word_not_neutral b (legal_neutral hb h)

/-- Conditional iteration receiver. Every coefficient's support must be linked to the
true occupied RG operations; this theorem does not construct the RG map. -/
theorem all_steps_no_mass (support : ℕ → List (List Bool))
    (h0 : ∀ w ∈ support 0, neutral w)
    (step : ∀ k w, w ∈ support (k+1) → Legal (support k) w) :
    ∀ k b, [b,b] ∉ support k := by
  have h : ∀ k w, w ∈ support k → neutral w := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => intro w hw; exact legal_neutral ih (step k w hw)
  intro k b hb
  exact mass_word_not_neutral b (h k _ hb)

end T11FiniteChargeCore
