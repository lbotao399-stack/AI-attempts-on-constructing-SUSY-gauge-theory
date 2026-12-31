import ChargeLimit.OperatorLaw
import ChargeLimit.CharacterKernel

/-! A sector resolution for the exact field list of the article.
The domain assumptions refer only to the invariant subspace.
The resulting probability law is on a compact Hausdorff space.
Outside one exceptional set all its characters work, and on that
set the proof takes one fixed good representative. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS Tubes
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W)

lemma uniform_tube {k : ℕ} (l : Fin k → Paper.Field) {K : Set (ComplexPoints k)}
    (hc : IsCompact K) (hk : K ⊆ tube k) :
    ∃ C : ℝ, ∀ φ : F.Point, SpectralMoments (F.value φ) →
      ∀ z ∈ K, ‖analyticValue (F.value φ) l z‖ ≤ C := by
  obtain ⟨g,hg,he⟩ := analytic_test hk
  letI := isCompact_iff_compactSpace.mp hc
  obtain ⟨C,hC⟩ := F.uniform_joint l hg
  refine ⟨C,fun φ h z hz => ?_⟩
  exact (congrArg norm (he _ h l ⟨z,hz⟩)).trans_le (hC φ ⟨z,hz⟩)

variable [MeasurableSpace F.Point] [BorelSpace F.Point]

theorem good (hg : SpectralMoments (vacuumNumber (kinBase W)))
    (ha : Antisymmetric T) (hv : Scalars W) :
    ∀ᵐ φ ∂F.law, MomentAxioms (F.value φ) :=
  F.mean.pure hg (Eventually.of_forall fun φ =>
    ⟨F.fields φ ha,F.invariant_value φ hv⟩) F.moment_square

theorem representatives (h : ∀ᵐ φ ∂F.law, MomentAxioms (F.value φ))
    (hu : ‖T.vacuum‖ = 1) :
    ∃ r : F.Point → F.Point, WordMean F.law (F.value ∘ r) (vacuumNumber (kinBase W)) ∧
      ∀ φ, MomentAxioms (F.value (r φ)) := by
  classical
  haveI := F.probability hu
  obtain ⟨a,ha⟩ := h.exists
  let r (φ : F.Point) := if MomentAxioms (F.value φ) then φ else a
  refine ⟨r,F.mean.congr ?_,fun φ => ?_⟩
  · exact h.mono fun φ hp => congrArg F.value (if_pos hp).symm
  unfold r
  split
  · assumption
  exact ha

end ChargeLimit.Vacua.Family

namespace ChargeLimit.Physical.Unseparated
open Ordered GNS Vacua
variable {T : QuantumTheory} (H : Unseparated T)

theorem resolve (hd : Vacua.Fixed H.W ≤ T.domain) (hr : RegularShear H.W) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : MeasurableSpace S) (_ : BorelSpace S) (P : Measure S) (A : S → QuantumTheory),
      OperatorLaw H P A := by
  obtain ⟨F⟩ := (defined_iff H.W).mp (defined_of_domain H.W hd)
  letI : MeasurableSpace F.Point := borel F.Point
  haveI : BorelSpace F.Point := ⟨rfl⟩
  haveI := F.probability H.vacuum_unit
  have hv := (regular_iff H.W).mp hr
  obtain ⟨r,hm,hs⟩ := F.representatives (F.good H.spectral H.antisymmetric hv) H.vacuum_unit
  choose A ha using fun s => SectorModel.exists_of (hs s)
  have he (s : F.Point) : Preserves T (A s) :=
    F.preserves (r s) (base (ha s).valid) (ha s).core (ha s).value
  refine ⟨F.Point,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    F.law,A,H.assemble hd hm hs ha he ?_⟩
  intro k l K hc hk
  obtain ⟨C,hC⟩ := F.uniform_tube l hc hk
  refine ⟨C,fun s z hz => ?_⟩
  rw [(ha s).analytic l (hk hz)]
  exact hC (r s) (hs s).toSpectralMoments z hz

theorem resolve_smooth (hd : SmoothDomain T) (hr : RegularShear H.W) :
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (A : S → QuantumTheory),
      OperatorLaw H P A := by
  obtain ⟨S,_,_,_,_,_,P,A,hA⟩ := H.resolve (fixed_domain H.W hd) hr
  exact ⟨S,inferInstance,P,A,hA⟩

end ChargeLimit.Physical.Unseparated
