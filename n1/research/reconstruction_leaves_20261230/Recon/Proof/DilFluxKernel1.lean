import Recon.Proof.KernelInsert

/-! # A shrinking density in the first of two variables -/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex GoT LatticeGap Function

namespace Recon.Flow.Kern

/-- A shrinking density against a function that is continuous near `0`. -/
theorem one_lim {Φ : E4 → ℂ} {s : Set E4} (os : IsOpen s) (h0 : (0 : E4) ∈ s) (h : ContinuousOn Φ s) {e : ℕ → Test} (he : ShrinksTo 0 e) :
    Tendsto (fun j => ∫ x, Φ x * e j x) atTop (𝓝 (Φ 0)) := by
  have k := Regular.prod_lim (m := 1) (x₀ := fun _ => 0) (f := fun _ => e) (fun _ => he) (G := fun x => Φ (x 0))
    (os.preimage (continuous_apply (0 : Fin 1))) h0 (h.comp (continuous_apply (0 : Fin 1)).continuousOn fun x hx => hx)
  refine k.congr fun j => ?_
  rw [← (volume_preserving_funUnique (Fin 1) E4).integral_comp' (g := fun x => Φ x * e j x)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp

variable {H : E4 × E4 → ℂ} {O : Set (E4 × E4)} {s : Set E4} {k : Test}

theorem cont (oO : IsOpen O) (hH : ContinuousOn H O) (sub : ∀ x ∈ s, ∀ y ∈ tsupport k, (x, y) ∈ O) :
    ContinuousOn (uncurry fun x y => H (x, y) * k y) (s ×ˢ Set.univ) := by
  rintro ⟨x, y⟩ ⟨hx, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hy : y ∈ tsupport k
  · exact (hH.continuousAt (oO.mem_nhds (sub x hx y hy))).mul (k.continuous.comp continuous_snd).continuousAt
  · have : (uncurry fun x y => H (x, y) * k y) =ᶠ[𝓝 (x, y)] fun _ => 0 := by
      filter_upwards [((isClosed_tsupport (k : E4 → ℂ)).isOpen_compl.preimage continuous_snd).mem_nhds hy] with p hp
      change H p * k p.2 = 0
      rw [image_eq_zero_of_nmem_tsupport hp, mul_zero]
    exact continuousAt_const.congr this.symm

/-- The first point goes to `0`, the second is smeared. -/
theorem two_lim (oO : IsOpen O) (hH : ContinuousOn H O) (os : IsOpen s) (h0 : (0 : E4) ∈ s) (ck : HasCompactSupport k)
    (sub : ∀ x ∈ s, ∀ y ∈ tsupport k, (x, y) ∈ O) {e : ℕ → Test} (he : ShrinksTo 0 e) :
    Tendsto (fun j => ∫ p : E4 × E4, H p * (e j p.1 * k p.2)) atTop (𝓝 (∫ y, H (0, y) * k y)) := by
  have c := cont oO hH sub
  have c1 : ContinuousOn (fun x => ∫ y, H (x, y) * k y) s :=
    continuousOn_integral_of_compact_support (μ := volume) (f := fun x y => H (x, y) * k y) ck c fun x y _ hy => by
      beta_reduce
      rw [image_eq_zero_of_nmem_tsupport hy, mul_zero]
  refine (one_lim os h0 c1 he).congr' ?_
  filter_upwards [Regular.small_supp he (os.mem_nhds h0)] with j hj
  have i : Integrable (fun p : E4 × E4 => H p * (e j p.1 * k p.2)) (volume.prod volume) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (e j) ×ˢ tsupport k) fun p hp => ?_).mp ?_
    · exact ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hp)), subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩
    · refine ContinuousOn.integrableOn_compact ((Regular.shrinks_cpt he j).isCompact.prod ck.isCompact) ?_
      refine (hH.mono fun p hp => sub p.1 (hj hp.1) p.2 hp.2).mul (Continuous.continuousOn ?_)
      exact ((e j).continuous.comp continuous_fst).mul (k.continuous.comp continuous_snd)
  rw [show (volume : Measure (E4 × E4)) = volume.prod volume from rfl, integral_prod _ i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by beta_reduce; ring)

end Recon.Flow.Kern
