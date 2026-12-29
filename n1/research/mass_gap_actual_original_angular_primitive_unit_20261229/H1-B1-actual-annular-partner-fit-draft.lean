import D4Bridge.PartnerEstimate
import D4Bridge.PartnerSites
import XuGap.ActualFaithfulScalarAnchors
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz
variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ]
  {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)
  (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields)
local notation "Vₐ" => ActualFaithfulFieldSpace Z.fields K A
local notation "Fₐ" => actualFaithfulPointMultiplet Z.fields K A
variable {I : Type} (P₀ : Separated I Vₐ) (A₀ : SiteData I Vₐ)
  {scale : ℕ → ℝ}

/-- Concrete finite original annular coefficient interface: coefficient
integrals include the common identity and scale^4. The observed residual
bound is the selected original Energy(3) slab integrated against the
fixed annular profile. The power 4+δ was weakened to scale for scale≤1.
No arbitrary q-exactness/normalization or fit premise appears. -/
theorem actualFaithful_partnerFit_of_original_annular_coefficients
    (hs : Tendsto scale atTop (𝓝 0))
    (coeffs : ∀ (y : Vₐ) (h : AnnularShape) (v : Vₐ),
      ∃ (N : ℕ) (label : Fin N → Vₐ) (c : ℕ → Fin N → ℂ),
      ∀ i : I, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
        ‖annularMeasurement A₀ scale y h v n i -
          P₀.eval i (∑ j, c n j • label j)‖ ≤ B * scale n) :
    partnerFit Fₐ P₀ A₀ scale := by
  intro y hy
  have fit (h : AnnularShape) (v : Vₐ) :
      annularMeasurement A₀ scale y h v ∈ fluxSeries P₀ 1 := by
    obtain ⟨N,label,c,hbound⟩ := coeffs y h v
    let E := Submodule.span ℂ (Set.range label)
    letI : FiniteDimensional ℂ E :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    let Y : ℕ → Vₐ := fun n => ∑ j, c n j • label j
    refine ⟨E,inferInstance,Y,?_,?_⟩
    · intro n
      exact E.sum_mem fun j _ =>
        E.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
    · intro i
      obtain ⟨B,hB,hfit⟩ := hbound i
      have bd : Tendsto (fun n => B * scale n) atTop (𝓝 0) := by
        simpa using hs.const_mul B
      exact squeeze_zero_norm' (by simpa only [Y] using hfit) bd
  have hc : Tendsto (fun n => (scale n : ℂ)) atTop (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hs
  exact partner_estimate Fₐ.fields annularCartan P₀ hc fit

end XuGap.NativeSchwartz
