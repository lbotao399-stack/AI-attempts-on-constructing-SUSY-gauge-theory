import Paper.Marginal
import Paper.Physical

/-! # Exact first integration with arbitrary ordered sources

A forward plaquette in a marked field depends on the discarded links.
Average the entire exterior polynomial with the Wilson weight before
applying the massless Gaussian at the retained transport. -/

namespace Paper.Retained
open MeasureTheory Module
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

/-- Unnormalized conditional polynomial. No division at zeros of the density. -/
def source (w : Weight N) (F : GaugeField (N*2) → Grassmann N) (V : GaugeField N) :
    Grassmann N :=
  ∑ i, (∫ U, (w.density (insert V U) : ℂ) *
    (finBasis ℂ (Grassmann N)).coord i (F (insert V U)) ∂gaugeMeasure (N*2)) •
      finBasis ℂ (Grassmann N) i

lemma coord_integrable (w : Weight N) {F : GaugeField (N*2) → Grassmann N}
    (h : Tame F) (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    Integrable (fun U => (w.density (insert V U) : ℂ) * φ (F (insert V U)))
      (gaugeMeasure (N*2)) := by
  have m := insert_continuous (N:=N)
  have t : Continuous (insert V) := m.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,M,b⟩ := h φ
  exact ((Complex.continuous_ofReal.comp (slice w V)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mul_bdd (c:=M)
      (a.comp t.measurable).aestronglyMeasurable (ae_of_all _ fun U => b _)

/-- A coordinate-free characterization of the integral defining source. -/
theorem evaluate (w : Weight N) {F : GaugeField (N*2) → Grassmann N}
    (h : Tame F) (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    φ (source w F V) = ∫ U, (w.density (insert V U) : ℂ) * φ (F (insert V U))
      ∂gaugeMeasure (N*2) := by
  unfold source
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,← integral_mul_const]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [mul_assoc,← Finset.mul_sum]
    rw [Tame.expand F φ (insert V U)]
    rfl
  · exact fun _ _ => (coord_integrable w h V _).mul_const _

/-- All coefficients are zero wherever the retained density vanishes. -/
theorem zero (w : Weight N) (F : GaugeField (N*2) → Grassmann N)
    {V : GaugeField N} (h : density w V = 0) : source w F V = 0 := by
  have z (U : GaugeField (N*2)) : w.density (insert V U) = 0 :=
    ((w.nonneg _).eq_or_lt.resolve_right fun p =>
      ((positive_iff w V).mpr ⟨_,section_links V U,p⟩).ne' h).symm
  simp only [source,z,Complex.ofReal_zero,zero_mul,integral_zero,zero_smul,Finset.sum_const_zero]

/-- The vacuum word and any observable already in the retained variables. -/
theorem pulled (w : Weight N) (A : GaugeField N → Grassmann N) (V : GaugeField N) :
    source w (A ∘ fermionLinks) V = (density w V : ℂ) • A V := by
  simp only [source,Function.comp_apply,section_links,integral_mul_const,
    integral_complex_ofReal,density,mul_smul,← Finset.smul_sum]
  exact congrArg (fun z => (density w V : ℂ) • z) ((finBasis ℂ (Grassmann N)).sum_repr (A V))

/-- One exact identity for every target source, including fine plaquette
factors, with its original seam, contacts and order of generators. -/
theorem integral (β : ℝ) (hc : IsCutoff c) {F : GaugeField (N*2) → Grassmann N} (h : Tame F) :
    latticeIntegral β c F =
      ∫ V, berezin (gaussian (onSpin chargeConj * overlap (opposite N) V) *
        source (wilsonFamily N β hc) F V) ∂gaugeMeasure N := by
  let w := wilsonFamily N β hc
  refine (disintegrate (integrand_integrable (opposite N) w h)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  let φ := berezin ∘ₗ (LinearMap.mulLeft ℂ (gaussian (onSpin chargeConj * overlap (opposite N) V)))
  refine Eq.trans ?_ (evaluate w h V φ).symm
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [integrand,pairForm,section_links,φ,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  rfl

theorem vacuum (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) =
      ∫ V, (density (wilsonFamily N β hc) V : ℂ) *
        berezin (gaussian (onSpin chargeConj * overlap (opposite N) V)) ∂gaugeMeasure N := by
  rw [integral β hc (tame_const _)]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  have p := pulled (wilsonFamily N β hc) (fun _ => 1) V
  simp only [Function.comp_def] at p
  dsimp only
  rw [p,mul_smul_comm,mul_one,map_smul,smul_eq_mul]

end
end Paper.Retained
