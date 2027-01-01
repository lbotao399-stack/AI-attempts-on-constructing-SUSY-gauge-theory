import ActualU01FixedCollarRegulatorTransfer432
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Normed.Ring.Basic
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace ActualFiniteRegulatorProduct
variable {X P : Type*} [MeasurableSpace X] [DecidableEq P]

theorem subordinate_coeff (ps : Finset P) (w r : P → X → ℂ) (F : X → ℂ)
    (T : Finset P) (hT : T ⊆ ps) (x : X) :
    coeff ps w (fun p u => w p u * r p u) F T x =
      (F x * ∏ p ∈ ps, w p x) * ∏ p ∈ T, r p x := by
  unfold coeff
  rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff hT (f:=fun p=>w p x)]
  ring

theorem subordinate_coeff_integrable (μ : Measure X) (ps : Finset P) (w r : P → X → ℂ) (F : X → ℂ)
    (hF : Integrable (fun x => F x * ∏ p ∈ ps, w p x) μ)
    (hm : ∀ p ∈ ps, Measurable (r p))
    (hbound : ∀ p ∈ ps, ∀ x, ‖r p x‖ ≤ 1)
    (T : Finset P) (hT : T ∈ ps.powerset) :
    Integrable (coeff ps w (fun p u => w p u * r p u) F T) μ := by
  have ht := Finset.mem_powerset.mp hT
  have he : coeff ps w (fun p u => w p u * r p u) F T =
      fun x => (F x * ∏ p ∈ ps, w p x) * ∏ p ∈ T, r p x := by
    funext x
    exact subordinate_coeff ps w r F T ht x
  rw [he]
  have hmeas : Measurable (fun x => ∏ p ∈ T, r p x) :=
    Finset.measurable_prod T (fun i hi => hm i (ht hi))
  apply hF.mono (hF.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
  filter_upwards [] with x
  rw [norm_mul]
  have hP : ‖∏ p ∈ T, r p x‖ ≤ 1 := by
    apply (Finset.norm_prod_le T _).trans
    have hp : ∏ p ∈ T, ‖r p x‖ ≤ ∏ p ∈ T, (1:ℝ) :=
      Finset.prod_le_prod (fun i hi => norm_nonneg _) (fun i hi => hbound i (ht hi) x)
    simpa using hp
  simpa using mul_le_mul_of_nonneg_left hP (norm_nonneg (F x * ∏ p ∈ ps, w p x))

#print axioms subordinate_coeff
#print axioms subordinate_coeff_integrable
end ActualFiniteRegulatorProduct
