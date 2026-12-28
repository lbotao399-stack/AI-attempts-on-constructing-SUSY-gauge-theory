import HeldLower

/-!
# The absolute Fock estimate before any vacuum division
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

def basicLetter (z : Source n) : State n →ₗ[ℂ] State n :=
  if z.1 then insertField z.2 else eraseField z.2

def boundedLetters (A : Source n → State n →ₗ[ℂ] State n) : Prop :=
  ∀ z f, ‖A z f‖ ≤ slotSum z.2 * ‖f‖

theorem letter_price (v : Fields n) : ‖v‖ ≤ slotSum v :=
  self_inner_test v (slotSum_nonneg v) (slot_bound v v (slot_field v))

theorem basic_bounded (n : ℕ) : boundedLetters (basicLetter (n:=n)) := by
  intro z f
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (letter_price z.2) (norm_nonneg f))
  unfold basicLetter
  split
  · exact insert_norm _ _
  · exact erase_norm _ _

theorem projected_bounded [NeZero n] {U : Config n} {B : ℝ} (d : Band U B) :
    boundedLetters (initialLetter d) := by
  intro z f
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (letter_price z.2) (norm_nonneg f))
  unfold initialLetter
  split
  · exact (insert_norm _ _).trans (mul_le_mul_of_nonneg_right (particle_contract d _) (norm_nonneg _))
  · refine (erase_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold hole
    rw [←onFields_projection _ d.hH d.hh]
    exact projection_contraction (occupied d.H) z.2

variable {A : Source n → State n →ₗ[ℂ] State n}

theorem plain_letters (h : boundedLetters A) (l : List (Source n)) (f : State n) :
    ‖letters A l f‖ ≤ wordSize l * ‖f‖ := by
  induction l with
  | nil => simp [letters,wordSize]
  | cons z l ih =>
    rw [letter_action,show wordSize (z::l) = slotSum z.2*wordSize l from rfl,mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left ih (slotSum_nonneg _))

def plainAction (A : Source n → State n →ₗ[ℂ] State n) (P : WordSum n) (f : State n) :=
  (P.map (fun z => z.1 • letters A z.2 f)).sum

theorem plain_bound (h : boundedLetters A) (P : WordSum n) (f : State n) :
    ‖plainAction A P f‖ ≤ wordCost 1 P * ‖f‖ := by
  induction P with
  | nil => simp [plainAction,wordCost]
  | cons z P ih =>
    change ‖z.1 • letters A z.2 f + plainAction A P f‖ ≤ (wordWeight 1 z + wordCost 1 P)*‖f‖
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [wordWeight,one_pow,one_mul,mul_assoc,norm_smul]
    exact mul_le_mul_of_nonneg_left (plain_letters h _ _) (norm_nonneg _)

theorem plus_unit (n : ℕ) [NeZero n] : ‖plusKet n‖ = 1 := by
  obtain ⟨_,y,e⟩ := plus_choice n
  rw [e,roster_norm y]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.letter_price
#print axioms XuGap.MagneticGrid.basic_bounded
#print axioms XuGap.MagneticGrid.projected_bounded
#print axioms XuGap.MagneticGrid.plain_letters
#print axioms XuGap.MagneticGrid.plain_bound
#print axioms XuGap.MagneticGrid.plus_unit
