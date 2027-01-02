import ExactContacts.TrialGrid

/-!
# Lagrange bounds for every subset of the small trial grid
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

variable {x : ℝ} {s : Finset (Fin J)}

theorem divisor_le (p : 1 ≤ R) (h : |x| ≤ 1) (j : Fin 4) {i l : Fin J} (e : i ≠ l) :
    ‖eval (x:ℂ) (Lagrange.basisDivisor (trial R j i : ℂ) (trial R j l))‖ ≤ 3*(J:ℝ)*R := by
  have b : 0 < J := Fin.pos i
  have a : ‖(x:ℂ)-(trial R j l : ℂ)‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [trial_abs p j l,h]
  have v := inv_anti₀ (by positivity : (0:ℝ) < 1/(J*R)) (trial_gap p j e)
  rw [one_div,inv_inv] at v
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,norm_inv]
  exact (mul_le_mul v a (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem basis_le (p : 1 ≤ R) (h : |x| ≤ 1) (j : Fin 4) {i : Fin J} (e : i ∈ s)
    (c : s.card = k+1) :
    ‖eval (x:ℂ) (Lagrange.basis s (fun l => (trial R j l:ℂ)) i)‖ ≤ (3*(J:ℝ)*R)^k := by
  rw [Lagrange.basis,eval_prod,norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun l hl => divisor_le p h j (Finset.ne_of_mem_erase hl).symm)).trans_eq ?_
  rw [Finset.prod_const,Finset.card_erase_of_mem e,c,Nat.add_sub_cancel]

end ExactContacts.Fluctuation
