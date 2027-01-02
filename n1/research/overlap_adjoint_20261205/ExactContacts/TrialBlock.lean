import ExactContacts.TrialLink

/-!
# Simultaneous Haar translations in an arbitrary finite set of links
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

omit [NeZero n]
abbrev Choices (n J : ℕ) := Link n → Sample J

def randomize (R : ℝ) (A U : Config n) (s : Finset (Link n)) (z : Choices n J) : Config n :=
  fun l => if l ∈ s then step (draw R (z l)) * U l else A l

theorem randomize_on (A U : Config n) (s : Finset (Link n)) (z : Choices n J)
    (l : Link n) (h : l ∈ s) :
    randomize R A U s z l = step (draw R (z l)) * U l := if_pos h

theorem randomize_add (A U : Config n) (s : Finset (Link n)) (z : Choices n J)
    (l : Link n) (i : Sample J) :
    randomize R A U (insert l s) (Function.update z l i) =
      Function.update (randomize R A U s z) l (step (draw R i) * U l) := by
  funext k
  by_cases h : k = l
  · subst k; simp [randomize]
  simp [randomize,h]

variable {F : Config n → ℂ} {t : ℝ} [NeZero J]

theorem block_avg {B : ℝ} (e : OnCurves d F) (p : 1 ≤ R) (b₀ : 1 ≤ B) (y : 0 ≤ t) (A U : Config n)
    (s : Finset (Link n)) (reach : ∀ l ∈ s, Reaches R B (A l) (U l)) :
    avg (fun z : Choices n J => damp (t * (price d J B ^ 4)^s.card)
      (F (randomize R A U s z))) ≤
      damp t (F A) + s.card * (4 * excess d J) := by
  induction s using Finset.induction_on with
  | empty =>
    have v (z : Choices n J) : randomize R A U ∅ z = A := by ext1 l; simp [randomize]
    simp only [v,Finset.card_empty,pow_zero,mul_one,avg_const,Nat.cast_zero,zero_mul,add_zero,
      le_refl]
  | @insert l s a ih =>
    have u := zero_le_one.trans (price_one d (NeZero.pos J) b₀)
    have b (z : Choices n J) := link_avg (J:=J) e p b₀
      (mul_nonneg y (pow_nonneg (pow_nonneg u 4) s.card)) (randomize R A U s z) l (U l) (A l)
      (reach l (Finset.mem_insert_self _ _))
    have r (z : Choices n J) : Function.update (randomize R A U s z) l (A l) =
        randomize R A U s z := by
      have v : randomize R A U s z l = A l := if_neg a
      exact v ▸ Function.update_eq_self l (randomize R A U s z)
    rw [Finset.card_insert_of_not_mem a,pow_succ,←mul_assoc,←avg_replace _ l]
    simp only [randomize_add]
    simp only [r] at b
    refine (avg_mono b).trans ?_
    rw [avg_add,avg_const]
    exact (add_le_add_right (ih fun j c => reach j (Finset.mem_insert_of_mem c)) _).trans_eq (by push_cast; ring)

end ExactContacts.Fluctuation
