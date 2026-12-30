import XuGap.WardContactRegular
import XuGap.ActualFilledCenteredSeparated948
import XuGap.WardPositions

/-!
# Continuity through every deletion of a moving contact packet
-/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualFilledCenteredNative948 XuGap.ActualFilledCenteredSeparated948
namespace XuGap.WardContact

theorem pull_mark {I J E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : I → J) (a : J → ℂ) (b : List J → E) (l : List I) :
    mark a b (l.map f) = mark (fun i => a (f i)) (fun k => b (k.map f)) l := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,mark,mark,ih]
    rfl

variable {n k : ℕ} [NeZero n]

abbrev MovingRow (n : ℕ) := C(Config n, NativeRow n)

def atLinks (U : Config n) (l : List (MovingRow n)) :=
  l.map (fun f => f U)

theorem atLinks_cons (U : Config n) (f : MovingRow n) (l : List (MovingRow n)) :
    centered (atLinks U (f::l)) =
      row (f U) * centered (atLinks U l) +
        ∑ j : Fin l.length, ((-1:ℂ)^j.val * fineContact (f U) ((l.get j) U)) •
          centered (atLinks U (l.eraseIdx j.val)) := by
  unfold atLinks
  rw [List.map_cons,centered_cons,← mark_positions,pull_mark,mark_positions]

theorem regular_list (l : List (MovingRow n)) :
    Regular (fun U => centered (atLinks U l)) := by
  induction l using (measure (@List.length (MovingRow n))).wf.induction with
  | h l ih =>
    cases l with
    | nil => exact regular_const 1
    | cons f l =>
      simp only [atLinks_cons]
      refine regular_add (regular_mul (regular_row f.continuous) (ih l (Nat.lt_succ_self l.length))) ?_
      apply regular_sum
      intro j
      exact regular_scale (continuous_const.mul (continuous_fine f.continuous
        (l.get j).continuous)) (ih (l.eraseIdx j.val)
        (lt_of_le_of_lt (List.length_eraseIdx_le l j.val) (Nat.lt_succ_self l.length)))

theorem regular_centered (f : Config n → Fin k → NativeRow n) (hf : Continuous f) :
    Regular (fun U => centered (List.ofFn (f U))) := by
  let g : Fin k → MovingRow n := fun i => ⟨fun U => f U i,(continuous_apply i).comp hf⟩
  have h := regular_list (List.ofFn g)
  simp only [atLinks,List.map_ofFn] at h
  exact h

#print axioms XuGap.WardContact.pull_mark
#print axioms XuGap.WardContact.MovingRow
#print axioms XuGap.WardContact.atLinks
#print axioms XuGap.WardContact.atLinks_cons
#print axioms XuGap.WardContact.regular_list
#print axioms XuGap.WardContact.regular_centered

end XuGap.WardContact
