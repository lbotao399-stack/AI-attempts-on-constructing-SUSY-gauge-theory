import CarExchange

/-!
# Counting missing contractions before estimating a word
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

variable {e C b : ℝ} {j : ℕ} {f : State n}

def allowed (d : Band U B) (l : List (Fields n)) :=
  ∀ u ∈ l, u ∈ missing d.F ∧ ‖u‖ = 1

def stripBound (d : Band U B) (j : ℕ) (e b : ℝ) (f : State n) : Prop :=
  ∀ l : List (Fields n), l.length ≤ j → allowed d l → ‖strip l f‖ ≤ e^l.length*b

theorem stripBound.step (a : stripBound d j e b f) (u : Fields n)
    (h : u ∈ missing d.F ∧ ‖u‖ = 1) (k : ℕ) (q : k+1 ≤ j) :
    stripBound d k e (e*b) (eraseField u f) := by
  intro l len p
  have v : allowed d (u::l) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact h
    · exact p _ hv
  have t := a (u::l) (by rw [List.length_cons]; omega) v
  rwa [strip_cons,List.length_cons,pow_succ,mul_assoc] at t

theorem strip_one (a : costs T e C) (z : Source n) (l : List (Fields n))
    (h : allowed d l) (t : stripBound d j e b f) (q : l.length ≤ j) (p : 0 ≤ b) :
    ‖strip l (finalLetter T z f)‖ ≤ e^l.length*((C+l.length)*slotSum z.2*b) := by
  have u := a.1
  have v := a.2.1
  have r := slotSum_nonneg z.2
  induction l generalizing f b j with
  | nil =>
    have m : ‖f‖ ≤ b := by simpa only [List.length_nil,pow_zero,one_mul] using t [] q h
    simpa only [List.length_nil,Nat.cast_zero,add_zero,pow_zero,one_mul] using
      (a.2.2.1 z f).trans (mul_le_mul_of_nonneg_left m (mul_nonneg v r))
  | cons x l ih =>
    have d₀ := h x List.mem_cons_self
    have d₁ : allowed d l := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons] at q
    have i := ih d₁ (t.step x d₀ _ q) le_rfl (mul_nonneg u p)
    have k := a.2.2.2 x d₀.1 d₀.2 z
    have m := t l (by omega) d₁
    rw [strip_cons,exchange_letter,map_sub,map_smul,List.length_cons,pow_succ,Nat.cast_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    exact (add_le_add (mul_le_mul k m (norm_nonneg _) (by positivity)) i).trans_eq (by ring)

theorem strip_letter (a : costs T e C) (z : Source n)
    (t : stripBound d j e b f) (p : 0 ≤ b) :
    stripBound d j e ((C+j)*slotSum z.2*b) (finalLetter T z f) := by
  intro l q h
  refine (strip_one a z l h t q p).trans ?_
  have u := a.1
  have v := slotSum_nonneg z.2
  gcongr

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.stripBound.step
#print axioms XuGap.MagneticGrid.strip_one
#print axioms XuGap.MagneticGrid.strip_letter
