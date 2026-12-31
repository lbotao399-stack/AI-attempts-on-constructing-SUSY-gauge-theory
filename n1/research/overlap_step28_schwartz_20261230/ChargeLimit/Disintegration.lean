import ChargeLimit.SharpVariance
import ChargeLimit.SharpVacuum
import ChargeLimit.CharacterLaw
import ChargeLimit.VacuumScalars

/-! A decomposition with no cardinality hypothesis. Both the
positivity and invariance conditions are obtained at every character.
The spectral and ergodicity conclusions hold almost everywhere for
a single Borel probability measure. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.GNS
open Physical Ordered Vacua

theorem WordMean.pure {S : Type*} [MeasurableSpace S] {P : Measure S}
    {M : S → Word → ℂ} {m : Word → ℂ} (h : WordMean P M m)
    (hb : SpectralMoments m) (hs : ∀ᵐ s ∂P, LocalMoments (M s))
    (he : ∀ w, Integrable (fun s => ‖M s w‖^2) P ∧
      (∫ s, ‖M s w‖^2 ∂P) = fixedSquare m (ket w)) :
    ∀ᵐ s ∂P, MomentAxioms (M s) := by
  obtain ⟨B⟩ := test_family_exists
  have ht := h.compact.dominates.local_spectrum hs
    ((energy_iff_table hb.fields hb.invariant).mp hb.energy)
  have ha : ∀ᵐ s ∂P, ∀ c : B.Code,
      fixedSquare (M s) (ket (B.decode c)) = ‖M s (B.decode c)‖^2 :=
    ae_all_iff.mpr fun c =>
      h.sharp hs ⟨hb.fields,hb.invariant⟩ _ (he _).1 (he _).2
  filter_upwards [ht,hs,ha] with s ht' hs' ha'
  exact ⟨ht',hs'.ergodic B ha'⟩

def CompactLaw (m : Word → ℂ) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
    (_ : MeasurableSpace S) (_ : BorelSpace S) (P : Measure S) (M : S → Word → ℂ),
    IsProbabilityMeasure P ∧ (∀ w, Continuous fun s => M s w) ∧ WordMean P M m ∧
      (∀ᵐ s ∂P, MomentAxioms (M s))

theorem SpectralMoments.disintegrate {m : Word → ℂ} (h : SpectralMoments m)
    (hb : VacuumBounds m) : CompactLaw m := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert h.fields.positive
  let W := R.prior h.invariant Z h.fields
  have he : vacuumNumber (kinBase W) = m := funext fun w => R.moment h.invariant Z _ w
  have hu : ‖(R.theory h.invariant Z).vacuum‖ = 1 := R.vacuum_unit h.fields.unit
  have ha : Vacua.Antisymmetric (R.theory h.invariant Z) :=
    fun ρ σ α f u => DFunLike.congr_fun (R.antisymmetric h.fields ρ σ α f) u
  have hc := R.canonical h.invariant Z h.fields
  obtain ⟨F⟩ := (family_iff W).mpr ((rows_iff W hc).mp (he.symm ▸ hb))
  have hv := (scalars_iff W).mpr (he.symm ▸ h.shear)
  letI : MeasurableSpace F.Point := borel F.Point
  haveI : BorelSpace F.Point := ⟨rfl⟩
  refine ⟨F.Point,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    F.law,F.value,F.probability hu,F.continuous_value,?_,?_⟩
  · exact Eq.mp (congrArg (WordMean F.law F.value) he) F.mean
  exact F.mean.pure (he.symm ▸ h)
    (Eventually.of_forall fun φ => ⟨F.fields φ ha,F.invariant_value φ hv⟩) F.moment_square

end ChargeLimit.GNS
