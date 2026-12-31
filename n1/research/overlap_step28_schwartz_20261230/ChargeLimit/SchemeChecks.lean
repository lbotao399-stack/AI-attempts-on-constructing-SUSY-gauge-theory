import ChargeLimit.CommonTranslation
import ChargeLimit.LimitAntisymmetry
import ChargeLimit.LimitUnit
import ChargeLimit.LimitReflection
import ChargeLimit.CompactExchange
import ChargeLimit.DecodedLaw

/-! Which tests on a single signed table remain before vacuum
resolution? This equivalence applies to the canonical 26 component
scheme at all orders. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Reconstruction
open Physical Ordered GNS Reflection Coordinates Tubes
variable {L : Regulators} {P : ∀ k, Patch k} {m : Word → ℂ}

structure RowChecks (m : Word → ℂ) : Prop where
  lorentz : ∀ A, RowInvariant m 0 A
  exchange : Exchange m

structure SchemeChecks (P : ∀ k, Patch k) (L : Regulators) : Prop where
  sampled : Sampled P L
  normalized : ∀ᶠ n in atTop, L.denominator n ≠ 0
  reflected : AsymptoticReflection L
  rows : RowChecks (decoded P L)

theorem local_rows (h : LocalMoments m) : RowChecks m := by
  refine ⟨fun A => h.fields.positive.invariant_iff.mp h.invariant 0 A,?_⟩
  obtain ⟨T,W,_,he⟩ := h.cyclic
  rw [← he]
  intro u v _ _ l r f g _ _ hs
  simp only [vacuumNumber,vec,product_append,product,Module.End.mul_apply,
    W.local_ l r f g hs,map_smul,Submodule.coe_smul,inner_smul_right]
  rfl

theorem SchemeChecks.local_moments (h : SchemeChecks P L) (hn : shrink L = L) :
    LocalMoments L.table.moment := by
  obtain ⟨hc,he⟩ := (sampled_iff P).mp h.sampled
  have hp := (lattice_positive_iff hc he).mp h.reflected
  have hr := h.rows
  rw [h.sampled.decoded_eq] at hr
  exact ⟨{
    unit := hc.unit he.regular h.normalized
    positive := hp
    linear := fun l z f g u v => (he.regular.entry_form l u v).linear z f g
    tempered := fun l u v => (he.regular.entry_form l u v).continuous
    local_ := hr.exchange.local_ he.regular
    antisymmetric := canonical_antisymmetric hc he hn },
    (he.invariant_iff hp).mpr hr.lorentz⟩

theorem SchemeChecks.spectral (h : SchemeChecks P L) (hn : shrink L = L) :
    SpectralMoments L.table.moment :=
  Envelope.spectral ((sampled_iff P).mp h.sampled).2 (h.local_moments hn)

theorem scheme_checks_iff (hn : shrink L = L) : SchemeChecks P L ↔
    Sampled P L ∧ LocalMoments (decoded P L) := by
  constructor
  · intro h
    exact ⟨h.sampled,h.sampled.decoded_eq.symm ▸ h.local_moments hn⟩
  rintro ⟨h,hl⟩
  have hr := local_rows hl
  rw [h.decoded_eq] at hl
  obtain ⟨hc,he⟩ := (sampled_iff P).mp h
  have hu := (empty_value he.regular).trans hl.fields.unit
  exact ⟨h,hc.normalized blank_ordered (hu.trans_ne one_ne_zero),
    (lattice_positive_iff hc he).mpr hl.fields.positive,hr⟩

end ChargeLimit.Reconstruction
