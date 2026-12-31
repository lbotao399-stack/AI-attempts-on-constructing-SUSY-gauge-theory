import XuGap.BandColumns

/-!
# Smooth energy vectors and external bands

Take the supremum of the unit interval norms with polynomial weights.
Only the two external vectors in a compressed word carry a cutoff.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

structure EnergyPieces (D H : Type*) [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  piece : ℕ → D →ₗ[ℂ] H
  sep : ∀ u : D, (∀ k, piece k u = 0) → u = 0
  rapid : ∀ (p : ℕ) (u : D), BddAbove (Set.range fun k : ℕ =>
    (1+(k:ℝ))^p * ‖piece k u‖)

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H] (E : EnergyPieces D H)

def EnergyPieces.weight (p k : ℕ) : Seminorm ℂ D :=
  (1 + (k : NNReal))^p • (normSeminorm ℂ H).comp (E.piece k)

theorem EnergyPieces.weight_apply (p k : ℕ) (u : D) :
    E.weight p k u = (1+(k : ℝ))^p * ‖E.piece k u‖ := by
  simp [EnergyPieces.weight, NNReal.smul_def]

theorem EnergyPieces.bdd (p : ℕ) : BddAbove (Set.range (E.weight p)) := by
  rw [Seminorm.bddAbove_range_iff]
  intro u
  simpa only [EnergyPieces.weight_apply] using E.rapid p u

def EnergyPieces.p (r : ℕ) : Seminorm ℂ D := ⨆ k, E.weight r k

theorem EnergyPieces.dom (r k : ℕ) (u : D) :
    (1+(k : ℝ))^r * ‖E.piece k u‖ ≤ E.p r u := by
  rw [← E.weight_apply]
  exact (le_ciSup (E.bdd r) k) u

theorem EnergyPieces.least {r : ℕ} {u : D} {C : ℝ}
    (h : ∀ k : ℕ, (1+(k:ℝ))^r * ‖E.piece k u‖ ≤ C) : E.p r u ≤ C := by
  rw [EnergyPieces.p, Seminorm.iSup_apply (E.bdd r)]
  exact ciSup_le fun k => (E.weight_apply r k u).trans_le (h k)

theorem EnergyPieces.mono {r q : ℕ} (h : r ≤ q) (u : D) : E.p r u ≤ E.p q u := by
  apply E.least
  intro k
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp : 1 ≤ 1+(k:ℝ)) h) (norm_nonneg _)).trans (E.dom q k u)

theorem band_series {C : ℝ} (hc : 0 ≤ C) (n : ℕ) :
    (∑ j ∈ Finset.range n, C * (1/(1+(j:ℝ))^2)) ≤ 2*C := by
  let u (j : ℕ) := 2*C * (1/(1+(j : ℝ)))
  have h (j : ℕ) : C * (1/(1+(j:ℝ))^2) ≤ u j - u (j+1) := by
    refine (mul_le_mul_of_nonneg_left (band_telescope j) hc).trans_eq ?_
    unfold u
    ring
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_range_sub']
  exact (sub_le_self _ (by unfold u; positivity)).trans_eq (by simp [u])

def EnergyPieces.read (n : ℕ) : D →ₗ[ℂ] H :=
  ∑ j ∈ Finset.range n, E.piece j

theorem EnergyPieces.read_bound (n : ℕ) (u : D) : ‖E.read n u‖ ≤ 2 * E.p 2 u := by
  rw [EnergyPieces.read,LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (band_series (apply_nonneg (E.p 2) u) n))
  intro j _
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity),mul_comm]
  exact E.dom 2 j u

structure EnergyInput (n : ℕ) where
  includeBand : H →ₗ[ℂ] D
  outside : ∀ k : ℕ, n ≤ k → ∀ v, E.piece k (includeBand v) = 0
  contract : ∀ k v, ‖E.piece k (includeBand v)‖ ≤ ‖v‖

variable {E} {n : ℕ}

theorem EnergyInput.bound (a : EnergyInput E n) (r : ℕ) (v : H) :
    E.p r (a.includeBand v) ≤ (1+(n:ℝ))^r * ‖v‖ := by
  apply E.least
  intro k
  rcases lt_or_ge k n with h | h
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ 1+(k:ℝ))
      (show 1+(k:ℝ) ≤ 1+n by gcongr) r) (a.contract k v)
      (norm_nonneg _) (by positivity)
  · rw [a.outside k h, norm_zero, mul_zero]
    positivity

end XuGap
