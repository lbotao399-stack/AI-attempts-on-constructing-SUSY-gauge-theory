import ExactContacts.LogPrice

/-!
# A grid average uniform in the lower truncation and the polynomial coefficients
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {m : ℕ} {r h x : ℝ} {f : ℝ → ℂ} {D : ℝ → ℝ}

def rowPrice (d : ℕ) (R : ℝ) := price d 1 R * (1+2*((2*d:ℕ):ℝ))

theorem row_one (d : ℕ) (p : 1 ≤ R) : 1 ≤ rowPrice d R :=
  one_le_mul_of_one_le_of_one_le (price_one _ (by decide) p) (by simp)

theorem inverse_row (p : 1 ≤ R) (j : Fin 4) (u : |x| ≤ 1) (w : 1 ≤ D x)
    (v : ∀ i : Fin J, 0 ≤ D (trial R j i) ∧ D (trial R j i) ≤ 7)
    (e : Section D d f) (a : 0 ≤ r) (t : 0 < h) (b : J = 4^m)
    (q : max 1 (r/h) ≤ 2^m) :
    avg (fun i : Fin J => inverseTest d r h (f (trial R j i))) ≤
      rowPrice d R * inverseTest d r h (f x) := by
  haveI : NeZero J := ⟨by rw [b]; positivity⟩
  let A := price d 1 R * inverseTest d r h (f x)
  let g := fun i : Fin J => inverseTest d r h (f (trial R j i))
  have c : 1 ≤ A := one_le_mul_of_one_le_of_one_le (price_one _ (by decide) p) (inverse_one _ _ _ _)
  have z (i : Fin J) : g i ≤ A*2^m :=
    ((inverse_bound _ a t _).trans q).trans (le_mul_of_one_le_left (by positivity) c)
  change avg g ≤ _
  have y (k : ℕ) (n : k < m) :
      ((Finset.univ.filter (fun i => A*2^k < g i)).card:ℝ) ≤ ((2*d:ℕ):ℝ)/4^k * J := by
    have l : J = 4^k*4^(m-k) := by rw [←pow_add,Nat.add_sub_of_le n.le,b]
    have s := stride_few p j u w v e l
    have h₀ : (Finset.univ.filter (fun i => A*2^k < g i)).card ≤ 2*d*4^(m-k) := by
      refine le_trans (Finset.card_le_card ?_) s
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge fun y =>
        not_le_of_gt (Finset.mem_filter.mp hi).2 (inverse_trial a t p y)⟩
    refine (Nat.cast_le (α:=ℝ) |>.mpr h₀).trans_eq ?_
    rw [l]
    push_cast
    rw [←mul_assoc (2*(d:ℝ)/4^k),
      div_mul_cancel₀ _ (by positivity)]
  have i := layers (f:=g) (zero_le_one.trans c) (2*d) y
  simp only [min_eq_left (z _)] at i
  exact i.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (zero_le_one.trans c)).trans_eq (by unfold A rowPrice;ring))

end ExactContacts.Fluctuation
