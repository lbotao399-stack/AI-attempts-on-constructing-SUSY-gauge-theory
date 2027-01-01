import Su2Spatial.Tilt

/-! Every unsigned shift of the link coordinates acts by the already
checked signed transformation on the exterior algebra. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {n : Shape}

theorem site_origin {b : ℕ} [NeZero b] (c : Fin b) : cls b c.val = c := by
  apply Fin.ext
  have h := cls_value (n:=b) (c.val:ℤ)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact_mod_cast h

theorem site_move (t : Site n) :
    ∃ τ : Move n, ∀ x, τ.site x = x + t := by
  refine ⟨translate (fun j => (coord t j).val),?_⟩
  intro x
  apply site_ext
  intro j
  change coord (shiftSite (fun j => (coord t j).val) x) j = _
  rw [coord_shift,site_origin]
  fin_cases j <;> rfl

theorem mass_move (r : FixedRegulator) (m : ℝ) (τ : Move r.geometry.n)
    (U : r.gaugeConfig) : massWeight r m (τ.cfg U) = massWeight r m U := by
  rw [massWeight,massWeight,τ.density_cfg]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h]
  have hv := τ.field U r.geometry.even h m 1
  rw [map_one,field_empty,field_empty] at hv
  rw [hv]

theorem moved_integral (τ : Move n) (F : Config n → ℝ) :
    (∫ U, F (τ.cfg U) ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  exact τ.integral_cfg fun U => (F U:ℂ)

theorem patch_invariant (r : FixedRegulator) (m : ℝ) {I : Type}
    (f : I → Link r.geometry.n) (A : Set (I → SU2)) (hA : MeasurableSet A)
    (t : Site r.geometry.n) :
    (∫ U in (fun U => U ∘ (fun i => ((f i).1+t,(f i).2))) ⁻¹' A,
      massWeight r m U / massZ r m ∂linkMeasure r.geometry.n) =
    ∫ U in (fun U => U ∘ f) ⁻¹' A,
      massWeight r m U / massZ r m ∂linkMeasure r.geometry.n := by
  obtain ⟨τ,hτ⟩ := site_move t
  have hm (g : I → Link r.geometry.n) :
      MeasurableSet ((fun U : r.gaugeConfig => U ∘ g) ⁻¹' A) :=
    hA.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (g i))
  rw [← integral_indicator (hm _),← integral_indicator (hm _),← moved_integral τ
    (((fun U : r.gaugeConfig => U ∘ f) ⁻¹' A).indicator
      (fun U => massWeight r m U / massZ r m))]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have ha : τ.cfg U ∘ f = U ∘ (fun i => ((f i).1+t,(f i).2)) := by
    funext i
    simp only [Function.comp_apply,Move.cfg,hτ]
  simp only [Set.indicator,mass_move]
  congr 1
  apply propext
  change U ∘ (fun i => ((f i).1+t,(f i).2)) ∈ A ↔ τ.cfg U ∘ f ∈ A
  rw [ha]

end Thermal.Su2Construction
end
