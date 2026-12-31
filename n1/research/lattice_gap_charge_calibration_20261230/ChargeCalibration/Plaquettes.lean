import ChargeCalibration.Tilt

namespace ChargeCalibration
open LatticeGap LatticeDag.Energy XuGap.ActualFiniteSU2OverlapU01
open Recon.Partition XuGap.ActualU1GaugeContinuityU01

abbrev Squares (n : ℕ) := Site n → Fin 4 → Fin 4 → Mat2

variable {n : ℕ}

/-- Trace (1) with profile one. Count one period even for the twisted lift. -/
noncomputable def bare (p : Squares n) : ℝ :=
  ∑ x, ∑ μ, ∑ ν, if μ < ν then 1 - traceReal (p x μ ν) / 2 else 0

noncomputable def count (n : ℕ) : ℝ := 6 * (n : ℝ)^4

theorem square_count (n : ℕ) :
    (∑ _x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1 : ℝ) else 0) = count n := by
  have h : (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1 : ℝ) else 0) = 6 := by
    have hc : (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (1 : ℕ) else 0) = 6 := by
      simp only [Fin.sum_univ_four]
      decide
    exact_mod_cast hc
  simp only [h, Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, count]
  push_cast
  ring

theorem bare_eq (p : Squares n) : bare p = count n - action p := by
  rw [← square_count]
  unfold bare action
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

noncomputable def density (p : Squares n) (β : ℝ) : ℝ :=
  ∏ x, ∏ μ, ∏ ν, if μ < ν then plaquetteWeight β (p x μ ν) else 1

theorem density_exp (p : Squares n) (β : ℝ) :
    (density p β : ℂ) = Complex.exp (β * (action p : ℂ)) * (density p 0 : ℂ) := by
  have h := prod_weight (β : ℂ) p
  simpa [weight_real, density, show ∀ u, plaquetteWeight 0 u = collar u from
    fun u => by simp [plaquetteWeight]] using h

theorem continuous_action (p : Config n → Squares n)
    (hp : ∀ x μ ν, Continuous fun U => p U x μ ν) :
    Continuous fun U => action (p U) := by
  unfold action
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun μ _ =>
    continuous_finset_sum _ fun ν _ => ?_
  split_ifs
  · exact (traceReal_continuous.comp (hp x μ ν)).div_const 2
  · exact continuous_const

end ChargeCalibration

#print axioms ChargeCalibration.square_count
#print axioms ChargeCalibration.bare_eq
#print axioms ChargeCalibration.density_exp
#print axioms ChargeCalibration.continuous_action
