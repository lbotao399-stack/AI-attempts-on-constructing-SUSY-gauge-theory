import ExactContacts.TrialBasis

/-!
# A polynomial large anywhere in the unit interval has few small trials
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Polynomial

variable {x B : ℝ} {s : Finset (Fin J)}

theorem interpolate_le (p : 1 ≤ R) (h : |x| ≤ 1) (j : Fin 4) (f : ℂ[X])
    (u : f.natDegree ≤ k) (c : s.card = k+1)
    (a : ∀ i ∈ s, ‖eval (trial R j i : ℂ) f‖ ≤ B) :
    ‖eval (x:ℂ) f‖ ≤ (k+1:ℕ) * (B*(3*(J:ℝ)*R)^k) := by
  have e : f.degree < s.card := lt_of_le_of_lt degree_le_natDegree
    (by exact_mod_cast (show f.natDegree < s.card by omega))
  have y := Lagrange.eq_interpolate (f:=f) (trial_inj p j).injOn e
  change f = ∑ i ∈ s, C (eval (trial R j i : ℂ) f) *
      Lagrange.basis s (fun l => (trial R j l:ℂ)) i at y
  conv_lhs => rw [y,eval_finset_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [←c,←nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  rw [eval_mul,eval_C,norm_mul]
  exact mul_le_mul (a i hi) (basis_le p h j hi c) (norm_nonneg _) ((norm_nonneg _).trans (a i hi))

theorem few_small (p : 1 ≤ R) (h : |x| ≤ 1) (j : Fin 4) (f : ℂ[X]) (u : f.natDegree ≤ k)
    (v : (k+1:ℕ) * (B*(3*(J:ℝ)*R)^k) < ‖eval (x:ℂ) f‖) :
    (Finset.univ.filter fun i : Fin J => ‖eval (trial R j i : ℂ) f‖ ≤ B).card ≤ k := by
  by_contra! r
  obtain ⟨s,a,b⟩ := Finset.exists_subset_card_eq (show k+1 ≤ _ from r)
  exact (not_le_of_gt v) (interpolate_le p h j f u b fun i hi => (Finset.mem_filter.mp (a hi)).2)

end ExactContacts.Fluctuation
