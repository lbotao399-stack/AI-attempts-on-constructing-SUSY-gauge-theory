import ChargeLimit.FluctCenter

/-! The exact matrix Wilson action is smooth in translated free-link coordinates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase cost gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

def energy (V : GaugeField N) (F : Links (Free N)) :=
  Laplace.action V (center V * F)

def amplitude (c : SU2 → ℝ) (V : GaugeField N) (F : Links (Free N)) :=
  Laplace.prefactor c V (center V * F)

lemma energy_cont (V : GaugeField N) : Continuous (energy V) :=
  (Laplace.action_cont V).comp (continuous_const.mul continuous_id)

lemma amplitude_cont (hc : IsCutoff c) (V : GaugeField N) : Continuous (amplitude c V) :=
  (Laplace.pre_cont hc V).comp (continuous_const.mul continuous_id)

lemma origin (V : GaugeField N) : energy V 1 = Optimum.minimum V / 4 := by
  rw [energy,mul_one,← value,Tree.wilson,Laplace.action]
  ring

lemma fields (V : GaugeField N) :
    ContDiff ℝ 2 (fun u => Laplace.point (fill V (center V * LocalHaar.put u))) := by
  refine contDiff_pi.mpr fun e => ?_
  simp only [Laplace.point,fill]
  by_cases h : e ∈ range (Haar.straight N)
  · obtain ⟨d,rfl⟩ := h
    simp only [Haar.put_at]
    exact contDiff_const
  simp only [Haar.put_away _ _ _ h]
  by_cases k : e ∈ range (TreeHaar.slot N)
  · obtain ⟨d,rfl⟩ := k
    simp only [Haar.put_at,Pi.mul_apply]
    exact contDiff_const.mul (Chart.link_smooth.comp (contDiff_apply ℝ _ d))
  simp only [Haar.put_away _ _ _ k]
  exact contDiff_const

lemma smooth (V : GaugeField N) : ContDiff ℝ 2 (Asymptotic.cost (energy V)) := by
  have he : Asymptotic.cost (energy V) = Thermal.Model.energy ∘
      (fun u => Laplace.point (fill V (center V * LocalHaar.put u))) := by
    funext u
    rw [Function.comp_apply,Thermal.Model.energy_value]
    rfl
  rw [he]
  exact (Thermal.Model.energy_smooth N).comp (fields V)

end ChargeLimit.Fluctuation
