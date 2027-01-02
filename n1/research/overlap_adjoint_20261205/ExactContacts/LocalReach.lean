import ExactContacts.LocalPenalty

/-!
# The finite trial test from a witness near each low-penalty configuration
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {t L B : ℝ} {K : ℕ}
omit [NeZero n]

def Neighbour (s : Finset (Link n)) (a : ℝ) (A U : Config n) :=
  ∀ l ∈ s, ‖fundamental (A l) - fundamental (U l)‖ ≤ a

theorem random_near (s : Finset (Link n)) (p : 1 ≤ R)
    (A U : Config n) (z : Choices n J) :
    Neighbour s (4/R) (randomize R A U s z) U := by
  intro l b
  rw [randomize_on A U s z l b]
  have w := Marked.chord_right (U l) (step (draw R (z l))) 1
  rw [one_mul,show fundamental 1 = 1 from rfl,norm_sub_rev _ (1:Mat2)] at w
  exact w.trans_le (draw_distance p _)

theorem neighbour_add {s : Finset (Link n)} {a b : ℝ} {A V U : Config n}
    (h : Neighbour s a A V) (e : Neighbour s b V U) : Neighbour s (a+b) A U := by
  intro l y
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fundamental (V l)) _).trans
    (add_le_add (h l y) (e l y))

theorem nearby_test [NeZero J] {s : Finset (Link n)} {F : Config n → ℂ} {P : Config n → ℝ}
    (e : OnCurves d F) (a : Supported s F) (p : 1 ≤ R) (b : 1 ≤ B) (w : 0 ≤ t)
    (m : s.card ≤ K) (l : 0 ≤ L) (h : sufficient d K J L) (y : ∀ U, 0 ≤ P U)
    (o : ∀ V, P V < J → ∃ A, Neighbour s (B/R) A V ∧ (J:ℝ) ≤ t*‖F A‖) :
    SampleBound s (cost F P (intensity d K J (B+4) t)) L 1 R J := by
  intro U
  have b₀ : 1 ≤ B+4 := by linarith
  have u : 0 ≤ intensity d K J (B+4) t := by unfold intensity; positivity
  by_cases r : ∃ z : Choices n J, P (randomize R U U s z) < J
  · obtain ⟨z,j⟩ := r
    obtain ⟨A,c,v⟩ := o _ j
    have k := neighbour_add c (random_near s p U U z)
    rw [←add_div] at k
    refine le_trans (avg_mono ?_) (probe_avg e p b₀ w A U s m v
      (fun i hi => reaches_near b₀ p (k i hi)) l h)
    intro i
    refine (cost_probe F y u l _).trans_eq ?_
    rw [a (randomize R U U s i) (randomize R A U s i) (fun j hj => by
      rw [randomize_on U U s i j hj,randomize_on A U s i j hj])]
  push_neg at r
  exact (avg_mono fun i => costly_probe F y u l h _ (r i)).trans_eq (avg_const _)

end ExactContacts.Fluctuation
