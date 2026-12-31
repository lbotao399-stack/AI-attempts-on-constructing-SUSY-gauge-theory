import ChargeLimit.AggregateEnergy
import ChargeLimit.MomentKernelChoice

/-! Separation of the field identities from spectrum and vacuum
uniqueness. Spectral support passes to a general law before any
Euclidean continuation is made for its members. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.GNS
open Physical Ordered Realization
variable {m : Word → ℂ}

structure LocalMoments (m : Word → ℂ) : Prop where
  fields : FieldNumbers m
  invariant : Invariant (entry m)

lemma LocalMoments.state (h : LocalMoments m) : InvariantState m :=
  ⟨h.fields.unit,h.fields.positive,h.invariant⟩

lemma LocalMoments.cyclic (h : LocalMoments m) :
    ∃ (T : QuantumTheory) (W : SectorBase T), ‖T.vacuum‖ = 1 ∧
      vacuumNumber (kinBase W) = m := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert h.fields.positive
  let W := R.prior h.invariant Z h.fields
  exact ⟨_,W,R.vacuum_unit h.fields.unit,funext fun w => R.moment h.invariant Z _ w⟩

lemma LocalMoments.spectral {B : TestFamily} {F : Set Test} (h : LocalMoments m)
    (hd : outside ⊆ closure F) (hz : ∀ f ∈ F, ∀ w : B.Code, zeroTest m f (B.decode w)) :
    SpectralMoments m := by
  refine ⟨h.fields,h.invariant,?_⟩
  obtain ⟨T,W,_,he⟩ := h.cyclic
  rw [← he] at hz ⊢
  exact Realization.energy W (spectrum_codes W B hd hz)

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
    {M : S → Word → ℂ} {C : ℝ}

lemma Dominates.test_moments (h : Dominates P M m C) (hs : ∀ᵐ s ∂P, LocalMoments (M s))
    {f : Test} {w : Word} (hw : CompactWord w) (hz : zeroTest m f w) :
    ∀ᵐ s ∂P, zeroTest (M s) f w := by
  obtain ⟨φ,hφ,ha⟩ := h.subsequence (hs.mono fun _ g => g.fields.positive)
    (compact_quadrature f (compact_ket hw)) hz
  filter_upwards [hs,ha] with s ht hu
  obtain ⟨T,W,_,he⟩ := ht.cyclic
  have hv := square_tend W f (ket w)
  rw [he] at hv
  have he' := tendsto_nhds_unique (hv.comp hφ.tendsto_atTop) hu
  rw [he'] at hv
  exact hv

theorem Dominates.local_spectrum (h : Dominates P M m C) (hs : ∀ᵐ s ∂P, LocalMoments (M s))
    (hb : spectralTable m) : ∀ᵐ s ∂P, SpectralMoments (M s) := by
  obtain ⟨B⟩ := test_family_exists
  obtain ⟨F,hF,hc,hd⟩ := dense_outside B
  haveI := hF.to_subtype
  have he : ∀ᵐ s ∂P, ∀ f : F, ∀ w : B.Code, zeroTest (M s) f.val (B.decode w) :=
    ae_all_iff.mpr fun f => ae_all_iff.mpr fun w =>
      h.test_moments hs (B.compact w) (hb f.val (hc f.property) _ (B.compact w))
  filter_upwards [hs,he] with s g hz
  exact g.spectral (B:=B) hd fun f hf => hz ⟨f,hf⟩

end ChargeLimit.GNS
