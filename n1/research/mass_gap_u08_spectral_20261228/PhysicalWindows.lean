import XuGap.AdmittedVariation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Low/high comparison certificate for an in-domain physical list

Thresholds are on the unscaled half-overlap. All integrals in
this certificate are paid from the same original denominator.
-/

open Filter Topology MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

structure WindowLaws (W : Family r) (q : XuGap.ActualU1FiniteSourceRequest r)
    (S : Set r.gaugeConfig) : Prop where
  finite : IntegrableOn (multiVariation r W (occurrences q) []) S (linkMeasure r.geometry.n)
  exact : ∀ δ,
    tupleIntegral r W (singularMark r δ) (occurrences q) [] S +
      tupleIntegral r W (1-singularMark r δ) (occurrences q) [] S =
      expectation r (weighted r W) q (fun _ => 1) S
  partition : ∀ δ,
    massIntegral r W (singularMark r δ) (occurrences q) [] S +
      massIntegral r W (1-singularMark r δ) (occurrences q) [] S =
      ∫ U in S, multiVariation r W (occurrences q) [] U ∂linkMeasure r.geometry.n
  rare : ∀ δ : ℝ,
    massIntegral r W (nearMark r (δ^2)) (occurrences q) [] S ≤
      ∫ U in S ∩ nearFlag r (δ^2), multiVariation r W (occurrences q) [] U
        ∂linkMeasure r.geometry.n
  low : Tendsto (fun δ => tupleIntegral r W (singularMark r δ) (occurrences q) [] S) (𝓝 0)
    (𝓝 (expectation r (weighted r W) q (fun _ => 1) (S ∩ (modeSector r 0)ᶜ)))
  high : Tendsto (fun δ => tupleIntegral r W (1-singularMark r δ) (occurrences q) [] S) (𝓝 0)
    (𝓝 (expectation r (weighted r W) q (fun _ => 1) (S ∩ modeSector r 0)))
  low_mass : Tendsto (fun δ => massIntegral r W (singularMark r δ) (occurrences q) [] S) (𝓝 0)
    (𝓝 (∫ U in S ∩ (modeSector r 0)ᶜ, multiVariation r W (occurrences q) [] U
      ∂linkMeasure r.geometry.n))
  high_mass : Tendsto (fun δ => massIntegral r W (1-singularMark r δ) (occurrences q) [] S) (𝓝 0)
    (𝓝 (∫ U in S ∩ modeSector r 0, multiVariation r W (occurrences q) [] U
      ∂linkMeasure r.geometry.n))

theorem window_laws {W : Family r} (w : FiniteReading r (weighted r W)) (h : radicalLaw r W)
    (q : XuGap.ActualU1FiniteSourceRequest r) (d : InDomain r q) (S : Set r.gaugeConfig) :
    WindowLaws r W q S where
  finite := admitted_variation r w q d S
  exact δ := admitted_split r q d (singularMark_borel r δ) (hit_cap r _) w S
  partition δ := admitted_partition r w q d S _ (singularWindow_measurable δ)
  rare δ := admitted_rare_price r w q d S (δ^2)
  low := low_to_singular r w h q d S
  high := high_to_regular r w h q d S
  low_mass := low_to_singular_mass r w h q d S
  high_mass := high_to_regular_mass r w h q d S

theorem all_physical_windows (q : XuGap.ActualU1FiniteSourceRequest r) (d : InDomain r q)
    (S : Set r.gaugeConfig) :
    WindowLaws r original q S ∧ WindowLaws r bareSource q S ∧ WindowLaws r centeredSource q S :=
  ⟨window_laws r (original_reading r) (original_radical r) q d S,
    window_laws r (bare_source_reading r) (bare_radical r) q d S,
    window_laws r (centered_source_reading r) (centered_radical r) q d S⟩

#print axioms XuGap.OriginalMeasure.Occupied.window_laws
#print axioms XuGap.OriginalMeasure.Occupied.all_physical_windows

end XuGap.OriginalMeasure.Occupied
