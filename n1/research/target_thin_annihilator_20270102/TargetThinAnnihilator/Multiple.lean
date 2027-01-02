import TargetThinAnnihilator.TwoPieces

/-! Ordered words of reduced insertions. A label can carry any list of coordinates, including the empty list. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable {α : Type*} (S : α → List n) (F : α → Grass n)
theorem excise_append (s t : List n) (X : Grass n) :
    excise (s ++ t) X = excise s (excise t X) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.cons_append, excise_cons, ih, excise_cons]

theorem excise_swap (s t : List n) (X : Grass n) :
    excise s (excise t X) = excise t (excise s X) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [excise_cons, ih, drop_excise, excise_cons]

omit [Fintype n] in
theorem strip_neg (s : List n) (M : Matrix n n ℂ) :
    strip s (-M) = -(strip s M) := by
  ext i j
  by_cases h : i ∈ s ∨ j ∈ s <;> simp [strip, h]

theorem excise_piece (s t : List n) (M : Matrix n n ℂ) (A : Grass n) :
    excise s (piece M t A) = piece (strip s M) t (excise s A) := by
  rw [piece, excise_mul, excise_full, excise_mul, excise_gauss, excise_gauss, strip_neg, piece]

def region (w : List α) : List n := w.flatMap S

def processed (M : Matrix n n ℂ) (w : List α) : Grass n :=
  (w.map fun i => piece M (S i) (F i)).prod

def clipped : List α → Grass n
  | [] => 1
  | i :: w => excise (region S w) (F i) * excise (S i) (clipped w)

def mask : List α → Matrix n n ℂ → Matrix n n ℂ
  | [], M => M
  | i :: w, M => strip (region S w) (M - strip (S i) M) + mask w (strip (S i) M)

theorem excise_one (s : List n) : excise s 1 = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [excise_cons, ih, map_one]

theorem excise_processed (s : List n) (M : Matrix n n ℂ) (w : List α) :
    excise s (processed S F M w) =
      processed S (fun j => excise s (F j)) (strip s M) w := by
  induction w with
  | nil => exact excise_one s
  | cons i w ih =>
    simp only [processed, List.map_cons, List.prod_cons] at *
    rw [excise_mul, excise_piece, ih]

theorem excise_clipped (s : List n) (w : List α) :
    clipped S (fun i => excise s (F i)) w = excise s (clipped S F w) := by
  induction w with
  | nil => rw [clipped, clipped, excise_one]
  | cons i w ih =>
    rw [clipped, clipped, ih, excise_mul, excise_swap _ s, excise_swap (S i) s]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.excise_append
#print axioms TargetThinAnnihilator.excise_swap
#print axioms TargetThinAnnihilator.strip_neg
#print axioms TargetThinAnnihilator.excise_piece
#print axioms TargetThinAnnihilator.region
#print axioms TargetThinAnnihilator.processed
#print axioms TargetThinAnnihilator.clipped
#print axioms TargetThinAnnihilator.mask
#print axioms TargetThinAnnihilator.excise_one
#print axioms TargetThinAnnihilator.excise_processed
#print axioms TargetThinAnnihilator.excise_clipped
