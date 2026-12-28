import XuGap.PairRows
import XuGap.PartnerRead
import XuGap.VacuumParity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Single-slot choices produce absolute squares

The Boolean argument records the parity of the first spectator.
Its phase changes by exactly the sign from the second copy.
-/

variable {n : ℕ}

def squares (W : Ket (Slot n)) : List (Line n) → Bra (Slot n) → ℝ
  | [], a => Complex.normSq (W a)
  | x::l, a => squares W l (centered charge x.row a) +
      squares W l (centered charge (partner x.row) a)

theorem squares_nonneg (W : Ket (Slot n)) (l : List (Line n)) (a : Bra (Slot n)) :
    0 ≤ squares W l a := by
  induction l generalizing a with
  | nil => exact Complex.normSq_nonneg _
  | cons x l ih => exact add_nonneg (ih _) (ih _)

theorem phase_step (d : Bool) (n : ℕ) (x y : ℂ) (p q : ℝ)
    (hs : Complex.I ^ n * x = phaseOf (!d) * p)
    (ht : Complex.I ^ n * (-y) = phaseOf (!d) * q) :
    Complex.I ^ (n+1) * (signOf d * (x-y)) = phaseOf d * ((p+q:ℝ):ℂ) := by
  calc
    _ = Complex.I * signOf d * (Complex.I ^ n * x + Complex.I ^ n * (-y)) := by
      rw [pow_succ]
      ring
    _ = _ := by rw [hs,ht,← mul_add,← mul_assoc,next_phase,Complex.ofReal_add]

variable [NeZero n] {U : Config n} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem split_squares (l : List (Line n)) {a b : Bra (Slot n)} (h : Mates a b)
    {d : Bool} (ht : parity a = signOf d • a) :
    Complex.I ^ l.length * allSplit l (double (original U)) a b =
      phaseOf d * (squares (original U) l a : ℂ) := by
  induction l generalizing a b d with
  | nil =>
    change Complex.I ^ 0 * (original U a * original U b) =
      phaseOf d * (Complex.normSq (original U a):ℂ)
    rw [h.evaluate e ha,pow_zero,one_mul,← Complex.mul_conj,← mul_assoc,← phase_original U ht]
  | cons x l ih =>
    rw [allSplit_cons,split_eval _ _ _ _ _ ht,squares,List.length_cons]
    apply phase_step
    · exact ih (h.center _) (next_parity ht _)
    · have t := ih (h.other x.row) (next_parity ht _)
      rw [map_neg] at t
      exact t

theorem paired_squares (l : List (Line n)) :
    moment U (l.map pairedWord).prod = (squares (original U) l 1 : ℂ) := by
  rw [actual_rotation ha]
  have h := split_squares e ha l Mates.unit (d := false) (by rw [parity_empty,signOf,one_smul])
  rw [phaseOf,one_mul] at h
  exact h

#print axioms XuGap.OriginalMeasure.Occupied.squares_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.phase_step
#print axioms XuGap.OriginalMeasure.Occupied.split_squares
#print axioms XuGap.OriginalMeasure.Occupied.paired_squares

end XuGap.OriginalMeasure.Occupied
