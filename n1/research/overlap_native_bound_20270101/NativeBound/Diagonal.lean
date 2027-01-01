import NativeBound.Control

/-! The one-loop trajectory field alone cannot bound every bare coupling uniformly over periods, even on the triangle i ≤ N. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}

def spike (tr : Trajectory) (i N : ℕ) : ℝ :=
  if i = N then (N:ℝ) / tr.a N else tr.β i N

theorem off (tr : Trajectory) (i : ℕ) : spike tr i =ᶠ[atTop] tr.β i := by
  filter_upwards [eventually_gt_atTop i] with n b
  exact if_neg b.ne

def diagonal (tr : Trajectory) : Trajectory :=
  { tr with
    β := spike tr
    β_nonneg := by
      intro i N
      unfold spike
      split
      · exact div_nonneg (Nat.cast_nonneg _) (tr.a_pos _).le
      · exact tr.β_nonneg _ _
    β_run := by
      intro i
      refine (tr.β_run i).congr' ?_
      filter_upwards [off tr i] with n e
      rw [e]
    m_lim := by
      intro i k
      refine (tr.m_lim i k).congr' ?_
      filter_upwards [off tr i] with n e
      rw [e] }

theorem spike_unbounded (tr : Trajectory) :
    ¬ Control (diagonal tr) (E := (· ≤ ·)) (fun i N _ => (diagonal tr).β i N) := by
  rintro ⟨b,bs,h⟩
  obtain ⟨C,_,u⟩ := bs.bound 1 zero_lt_one
  obtain ⟨n,v⟩ := exists_nat_gt C
  have a := (h n n le_rfl).trans (u n)
  change spike tr n n ≤ C * tr.a n ^ (-(1:ℝ)) at a
  rw [spike,if_pos rfl,Real.rpow_neg (tr.a_pos n).le,Real.rpow_one,← div_eq_mul_inv] at a
  exact (not_le_of_gt v) ((div_le_div_iff_of_pos_right (tr.a_pos n)).mp a)

end NativeBound

#print axioms NativeBound.off
#print axioms NativeBound.spike_unbounded
