import ExactContacts.TrialMean

/-!
# Progressive replacement of four coordinates of a unit quaternion
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

abbrev Sample (J : ℕ) := Fin 4 → Fin J

def draw (R : ℝ) (z : Sample J) (i : Fin 4) := trial R i (z i)

def partialRow (q : Fin 4 → ℝ) (R : ℝ) (m : ℕ) (z : Sample J) (i : Fin 4) :=
  if i.val < m then draw R z i else q i

theorem partial_old (q : Fin 4 → ℝ) (R : ℝ) (j : Fin 4) (z : Sample J) :
    partialRow q R j.val z j = q j := if_neg (lt_irrefl _)

theorem partial_new (q : Fin 4 → ℝ) (R : ℝ) (j : Fin 4) (z : Sample J) (i : Fin J) :
    partialRow q R (j.val+1) (Function.update z j i) =
      Function.update (partialRow q R j.val z) j (trial R j i) := by
  funext k
  by_cases t : k = j
  · subst k
    simp [partialRow,draw]
  have u : k.val ≠ j.val := fun r => t (Fin.ext r)
  rw [Function.update_of_ne t]
  by_cases b : k.val < j.val
  · simp [partialRow,draw,b,Nat.lt_succ_of_lt b,t]
  simp [partialRow,b,show ¬ k.val < j.val+1 by omega]

theorem partial_radius {q : Fin 4 → ℝ} (w : radiusSq q = 1) (p : 1 ≤ R)
    (m : ℕ) (z : Sample J) : 1 ≤ radiusSq (partialRow q R m z) := by
  rcases m with _|m
  · have s : partialRow q R 0 z = q := by ext i; simp [partialRow]
    rw [s,w]
  have b : 1 ≤ partialRow q R (m+1) z 0 := by
    simpa [partialRow,draw] using (trial_range p 0 (z 0)).1
  rw [radiusSq,Fin.sum_univ_four]
  nlinarith [sq_nonneg (partialRow q R (m+1) z 1),sq_nonneg (partialRow q R (m+1) z 2),
    sq_nonneg (partialRow q R (m+1) z 3)]

theorem partial_bound {q : Fin 4 → ℝ} (h : ∀ i, |q i| ≤ 1) (p : 1 ≤ R)
    (m : ℕ) (z : Sample J) : 0 ≤ radiusSq (partialRow q R m z) ∧
      radiusSq (partialRow q R m z) ≤ 7 := by
  have a : |partialRow q R m z 0| ≤ 2 := by
    unfold partialRow draw
    split
    · exact trial_abs p _ _
    exact (h _).trans (by norm_num)
  have b (i : Fin 4) (t : i ≠ 0) : |partialRow q R m z i| ≤ 1 := by
    unfold partialRow draw
    split
    · have y := trial_range p i (z i)
      rw [if_neg t,zero_add] at y
      rw [abs_of_nonneg y.1]
      exact y.2.trans ((div_le_one (by positivity)).mpr p)
    exact h _
  refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,?_⟩
  rw [radiusSq,Fin.sum_univ_four]
  have y (i) (t : i ≠ 0) : partialRow q R m z i ^ 2 ≤ 1 :=
    by simpa using pow_le_pow_left₀ (abs_nonneg _) (b i t) 2
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) a 2,sq_abs (partialRow q R m z 0),
    y 1 (by decide),y 2 (by decide),y 3 (by decide)]

end ExactContacts.Fluctuation
