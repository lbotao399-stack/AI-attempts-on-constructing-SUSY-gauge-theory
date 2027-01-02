import ExactContacts.Stride

/-!
# Interpolation on one residue class of the fine grid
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
variable {M K : ℕ} {x B : ℝ} {s : Finset (Fin J)}

theorem stride_polynomial (p : 1 ≤ R) (h : |x| ≤ 1) (j : Fin 4) (f : ℂ[X])
    (u : f.natDegree ≤ k) (c : s.card = k+1) (w : J = K*M)
    (r : ∀ i ∈ s, ∀ l ∈ s, i.val%M = l.val%M)
    (a : ∀ i ∈ s, ‖eval (trial R j i : ℂ) f‖ ≤ B) :
    ‖eval (x:ℂ) f‖ ≤ (k+1:ℕ) * (B*(3*(K:ℝ)*R)^k) := by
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
  have t : 0 < K := Nat.pos_of_mul_pos_right (by rw [←w]; exact Fin.pos i : 0 < K*M)
  rw [eval_mul,eval_C,norm_mul]
  apply mul_le_mul (a i hi) _ (norm_nonneg _) ((norm_nonneg _).trans (a i hi))
  rw [Lagrange.basis,eval_prod,norm_prod]
  conv_rhs => rw [←show (s.erase i).card = k by rw [Finset.card_erase_of_mem hi,c,Nat.add_sub_cancel],
    ←Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro l hl
  obtain ⟨d,b⟩ := Finset.mem_erase.mp hl
  have q : ‖(x:ℂ)-(trial R j l : ℂ)‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [trial_abs p j l,h]
  have v := inv_anti₀ (by positivity : (0:ℝ) < 1/(K*R)) (stride_gap p j w (r i hi l b) d.symm)
  rw [one_div,inv_inv] at v
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,norm_inv]
  exact (mul_le_mul v q (norm_nonneg _) (by positivity)).trans_eq (by ring)

end ExactContacts.Fluctuation
