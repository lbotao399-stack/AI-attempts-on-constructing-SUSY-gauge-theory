import DiagonalGrowth
import LocalWilson

/-! # Parity and growth of the physical sublist sum

At index divisible by four odd diagonals vanish. In this case it
suffices to control even moments, including the empty product.
-/
namespace Paper.Occupied
open MeasureTheory Reflection ConnectedCutoff
noncomputable section
variable {N : ℕ+} {j : ℕ} (x : Fin j → Lattice N) (hx : Function.Injective x)
    (d : ℝ) (F : (GaugeField (N*2) → Grassmann N) → ℂ)

include hx in
theorem diagonalSum_growth_even {C A : ℝ}
    (he : ∀ u ∈ bilinearSublists x, Even u.length →
      ‖F (diagonalProduct u)‖ ≤ C * A^u.length)
    (ho : ∀ u ∈ bilinearSublists x, Odd u.length → F (diagonalProduct u) = 0) :
    diagonalSum x d F ≤ C/2 * ((1 + d^2*A)^j + (1 - d^2*A)^j) := by
  let a := d^2/2*A
  have h₁ : 1 + d^2*A = 1 + 2*a := by unfold a; ring
  have h₂ : 1 - d^2*A = 1 + 2*(-a) := by unfold a; ring
  rw [h₁,h₂,← bilinearSublists_series x hx,← bilinearSublists_series x hx,
    ← Finset.sum_add_distrib,Finset.mul_sum,diagonalSum]
  refine Finset.sum_le_sum fun u hu => ?_
  rcases Nat.even_or_odd u.length with e|o
  · rw [e.neg_pow]
    refine (mul_le_mul_of_nonneg_left (he u hu e) (by positivity : 0 ≤ (d^2/2)^u.length)).trans_eq ?_
    unfold a
    rw [mul_pow]
    ring
  · rw [ho u hu o,norm_zero,mul_zero,o.neg_pow,add_neg_cancel,mul_zero]

variable (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
include hw

theorem diagonalProduct_odd (h : ∀ᵐ V ∂weightLaw (wilsonFamily N β hw),
    ∃ k : ℤ, latticeIndex (opposite N) (fermionLinks V) = 4*k)
    (u : List (Lattice N × Bool)) (hn : (u.map Prod.fst).Nodup) (ho : Odd u.length) :
    expectation β w (diagonalProduct u) = 0 := by
  rw [weightLaw_expectation β hw,baseMoment,integral_eq_zero_of_ae,zero_div]
  filter_upwards [weightLaw_regular (wilsonFamily N β hw),h] with V hv hk
  obtain ⟨k,hk⟩ := hk
  have he := physical_odd_bilinears _ _ hv hk V u hn ho
  exact (mul_eq_zero.mp ((physical_reading _ _ hv _).trans he)).resolve_right mass_ne

variable {D C A : ℝ} (hd : 0 < D) (l : Fin j → Field) (Z : Matrix Field Field ℂ)
include hx hd

theorem local_column_wilson_growth
    (h : ∀ u ∈ bilinearSublists x, ‖expectation β w (diagonalProduct u)‖ ≤ C * A^u.length) :
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor D m) * Real.sqrt j.factorial) *
        (C * (1 + D^2*A)^j) := by
  refine (local_column_wilson x β hw hd hx l Z).trans (mul_le_mul_of_nonneg_left
    (diagonalSum_growth x hx D _ h) ?_)
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (pairedFactor_nonneg hd _)) (Real.sqrt_nonneg _)

theorem local_column_wilson_even
    (hi : ∀ᵐ V ∂weightLaw (wilsonFamily N β hw),
      ∃ k : ℤ, latticeIndex (opposite N) (fermionLinks V) = 4*k)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0)
    (he : ∀ u ∈ bilinearSublists x, Even u.length →
      ‖expectation β w (diagonalProduct u)‖ ≤ C * A^u.length) :
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor D m) *
        Real.sqrt (∑ i, pairedDegree (l i)).factorial) *
        (C/2 * ((1 + D^2*A)^j + (1 - D^2*A)^j)) := by
  have ho := fun u hu => diagonalProduct_odd β hw hi u ((mem_bilinearSublists x u).mp hu).2
  refine (local_column_wilson_parity x β hw hd hx l Z hZ).trans (mul_le_mul_of_nonneg_left
    (diagonalSum_growth_even x hx D _ he ho) ?_)
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (pairedFactor_nonneg hd _)) (Real.sqrt_nonneg _)

end
end Paper.Occupied
