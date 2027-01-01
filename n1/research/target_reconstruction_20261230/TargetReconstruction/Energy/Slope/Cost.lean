import TargetReconstruction.Energy.Slope.Bounded

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Cost.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Use the exponential moment only on the set of high deficits.
The sign is used on its complement. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


theorem expense (g : Facts X) (s : Raw X c D P d)
    {θ : ℝ} {C : ℝ≥0∞} (hc : C ≠ ∞) (h : Rare X θ C) (i : ℕ) :
    IntegrableOn (fun x => Real.exp (θ * deficit X D i x)) (Icc X.lo X.hi) ∧
    (∫ x in Icc X.lo X.hi, Real.exp (θ * deficit X D i x)) ≤ C.toReal := by
  have m : AEStronglyMeasurable (fun x => Real.exp (θ * deficit X D i x))
      (volume.restrict (Icc X.lo X.hi)) :=
    (aemeasurable_const.mul (deficit_meas g s i)).exp.aestronglyMeasurable
  have p : 0 ≤ᶠ[ae (volume.restrict (Icc X.lo X.hi))]
      (fun x => Real.exp (θ * deficit X D i x)) := .of_forall fun _ => (Real.exp_pos _).le
  refine ⟨⟨m,(hasFiniteIntegral_iff_ofReal p).2 ((h s i).trans_lt hc.lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p m]
  exact ENNReal.toReal_mono hc (h s i)

theorem stop_loss {e u B H θ δ : ℝ} (p : 0 < θ) (r : 0 < δ) (b : 0 < B)
    (f : 0 ≤ u) (k : u ≤ B) (h : H ≤ -Real.log δ / θ → -e ≤ δ / B) :
    clip (-(u*e)) ≤ δ + δ * Real.exp (θ * H) := by
  by_cases l : H ≤ -Real.log δ / θ
  · have j := (mul_le_mul_of_nonneg_left (h l) f).trans (show u * (δ / B) ≤ δ by
      rw [← mul_div_assoc, div_le_iff₀ b]
      nlinarith)
    rw [mul_neg] at j
    exact (min_le_of_right_le (max_le j r.le)).trans (le_add_of_nonneg_right (by positivity))
  · have s : -Real.log δ < θ * H := by
      rw [mul_comm]
      exact (div_lt_iff₀ p).mp (lt_of_not_ge l)
    have m : 1 ≤ δ * Real.exp (θ * H) := by
      calc
        _ = δ * Real.exp (-Real.log δ) := by rw [Real.exp_neg,Real.exp_log r,mul_inv_cancel₀ r.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr s.le) r.le
    exact (clip_le_one _).trans (m.trans (le_add_of_nonneg_left r.le))

end SlopeSelection
