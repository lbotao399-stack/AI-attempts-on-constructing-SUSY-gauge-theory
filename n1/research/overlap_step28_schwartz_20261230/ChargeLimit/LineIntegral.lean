import ChargeLimit.Balance

import ChargeLimit.SchwartzIntegral

/-! Translation families for line integration. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace ChargeLimit.Spectrum

structure Envelope (g : ℝ → ℂ) : Prop where
  cont : Continuous g
  int : Integrable g
  moments : ∀ k : ℕ, Integrable (fun t => ‖t‖^k * ‖g t‖)

def family (v : X) (k : Test) (g : ℝ → ℂ) (t : ℝ) : Test :=
  g t • shiftBy (t • v) k

variable (v : X) (k : Test) {g : ℝ → ℂ}

lemma family_deriv (g : ℝ → ℂ) (t : ℝ) (n : ℕ) (x : X) :
    iteratedFDeriv ℝ n (family v k g t) x =
      g t • iteratedFDeriv ℝ n k (x-t • v) := by
  change iteratedFDeriv ℝ n (fun x => g t • k (x - t • v)) x = _
  rw [iteratedFDeriv_const_smul_apply', iteratedFDeriv_comp_sub]
  exact ((k.smooth n).comp (contDiff_id.sub contDiff_const)).contDiffAt

lemma family_meas (hg : Envelope g) (n : ℕ) (x : X) :
    AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (family v k g t) x) volume := by
  simp_rw [family_deriv]
  exact (hg.cont.smul (((k.smooth n).continuous_iteratedFDeriv le_rfl).comp
    (continuous_const.sub (continuous_id.smul continuous_const)))).aestronglyMeasurable

end ChargeLimit.Spectrum
