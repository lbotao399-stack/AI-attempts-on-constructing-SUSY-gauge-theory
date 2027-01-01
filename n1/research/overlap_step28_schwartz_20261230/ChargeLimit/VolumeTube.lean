import ChargeLimit.VolumePair

/-! Two geometric inclusions suffice for upper and lower comparisons of the Haar mass. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

namespace Volume
open Tree (Vec)
open Chart (link)
open Chart.Coordinates (log link_continuous)
variable {a b J K : ℝ}

variable (ν : Measure Vec) [ν.IsAddHaarMeasure]

lemma upper (h : ∀ g : SU2, sectionAt a r g ⊆ ball (log g) R) :
    haar (cap r) * ν (ball (0:Vec) a) ≤ ν (ball (0:Vec) R) := by
  rw [← swap ν]
  calc
    _ ≤ ∫⁻ _g : SU2, ν (ball (0:Vec) R) ∂haar := by
      apply lintegral_mono
      intro g
      exact (measure_mono (h g)).trans (le_of_eq (Measure.addHaar_ball_center ν (log g) _))
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

lemma lower (h : ∀ g ∈ cap b, ball (log g) R ⊆ sectionAt a r g) :
    ν (ball (0:Vec) R) * haar (cap b) ≤ haar (cap r) * ν (ball (0:Vec) a) := by
  rw [← swap ν]
  calc
    _ = ∫⁻ _g : SU2, ν (ball (0:Vec) R) ∂haar.restrict (cap b) := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ g : SU2, ν (sectionAt a r g) ∂haar.restrict (cap b) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=haar) (cap_measurable b)] with g hg
      rw [← Measure.addHaar_ball_center ν (log g)]
      exact measure_mono (h g hg)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end Volume

end ChargeLimit.Gibbs
