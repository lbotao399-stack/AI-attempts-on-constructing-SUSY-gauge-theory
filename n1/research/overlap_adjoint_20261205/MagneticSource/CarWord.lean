import CarTransport

/-!
# The original ordered excitation word and its exact evaluation after transport
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}

abbrev Source (n : ℕ) := Bool × Fields n

def initialLetter (d : Band U B) (s : Source n) : State n →ₗ[ℂ] State n :=
  if s.1 then insertField (particle d s.2) else eraseField (hole d s.2)

def finalLetter (T : BandSlope d) (s : Source n) : State n →ₗ[ℂ] State n :=
  if s.1 then insertField (birth d T s.2) else eraseField (removal d T s.2)

def letters (a : Source n → State n →ₗ[ℂ] State n) : List (Source n) → State n →ₗ[ℂ] State n
  | [] => LinearMap.id
  | z::w => (a z).comp (letters a w)

omit [NeZero n] in
theorem letter_action (a : Source n → State n →ₗ[ℂ] State n) (z : Source n) (w : List (Source n))
    (v : State n) : letters a (z::w) v = a z (letters a w v) := rfl

theorem transport_one (T : BandSlope d) {f g : State n} (a : Transported T.X f g) (z : Source n) :
    Transported T.X (initialLetter d z f) (finalLetter T z g) := by
  rcases z with ⟨_|_,v⟩
  · exact a.erase (hole d v)
  · have e := a.push (particle d v - T.X (particle d v))
    rw [(T.inverse _).2] at e
    exact e

theorem transport_letters (T : BandSlope d) {f g : State n} (a : Transported T.X f g)
    (w : List (Source n)) :
    Transported T.X (letters (initialLetter d) w f) (letters (finalLetter T) w g) := by
  induction w with
  | nil => exact a
  | cons z w ih => exact transport_one T ih z

theorem physical_bra (T : BandSlope d) {f g : State n} (a : Transported T.X f g)
    (w : List (Source n)) (l : List (Fields n)) (p : ∀ u ∈ l, u ∈ physicalPlus n) :
    ⟪filled l,letters (initialLetter d) w f⟫_ℂ = ⟪filled l,letters (finalLetter T) w g⟫_ℂ :=
  (transport_letters T a w).bra l fun u hu v =>
    ((physicalPlus n).mem_orthogonal _).mp (T.lower v) u (p u hu)

def strip : List (Fields n) → State n →ₗ[ℂ] State n
  | [] => LinearMap.id
  | u::l => (strip l).comp (eraseField u)

omit [NeZero n] in
theorem strip_cons (u : Fields n) (l : List (Fields n)) (f : State n) :
    strip (u::l) f = strip l (eraseField u f) := rfl

omit [NeZero n] in
theorem strip_inner (l r : List (Fields n)) (f : State n) :
    ⟪filled (l++r),f⟫_ℂ = ⟪filled r,strip l f⟫_ℂ := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih => rw [List.cons_append,filled,insert_adjoint,strip_cons,ih]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.letter_action
#print axioms XuGap.MagneticGrid.transport_one
#print axioms XuGap.MagneticGrid.transport_letters
#print axioms XuGap.MagneticGrid.physical_bra
#print axioms XuGap.MagneticGrid.strip_cons
#print axioms XuGap.MagneticGrid.strip_inner
