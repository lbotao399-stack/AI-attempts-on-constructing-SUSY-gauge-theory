import ChargeLimit.NativeConstruction
import ChargeLimit.SmallReflection
import ChargeLimit.SmallVacuum

/-! Necessity as well as sufficiency of the countable tests, relative
to the canonical regulator parametrization. No separate spectral,
ergodic or domain test is needed. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Reconstruction
open Ordered Physical Coordinates Rotation Reflection GNS Tubes
variable {L : Regulators} {B : TestFamily} {P : ∀ k, Patch k} {z y w : ℂ}

structure SmallChecks (P : ∀ k, Patch k) (L : Regulators) : Prop where
  sampled : Sampled P L
  normalized : ∀ᶠ n in atTop, L.denominator n ≠ 0
  reflected : CountedReflection L
  charts : ChartTests L

theorem small_local_iff (hn : shrink L = L) :
    SmallChecks P L ↔ Sampled P L ∧ LocalMoments (decoded P L) := by
  rw [← euclidean_local_iff hn]
  exact ⟨fun h => ⟨h.sampled,h.normalized,
    (counted_reflection_iff (sampled_regular h.sampled).1).mp h.reflected,h.charts⟩,
    fun h => ⟨h.sampled,h.normalized,
    (counted_reflection_iff (sampled_regular h.sampled).1).mpr h.reflected,h.charts⟩⟩

variable (B P)

theorem small_bounded_iff (hn : shrink L = L) :
    SmallChecks P L ∧ CountedVacuum B (decoded P L) ↔ BoundedLimit L := by
  rw [small_local_iff hn,← sampled_bounded P]
  constructor
  · rintro ⟨⟨h,hl⟩,hv⟩
    have hs : SpectralMoments (decoded P L) := by
      rw [h.decoded_eq] at hl ⊢
      exact Envelope.spectral ((sampled_iff P).mp h).2 hl
    exact ⟨h,hs,(counted_vacuum_iff B hl).mp hv⟩
  rintro ⟨h,hs,hv⟩
  have hl : LocalMoments (decoded P L) := ⟨hs.fields,hs.invariant⟩
  exact ⟨⟨h,hl⟩,(counted_vacuum_iff B hl).mpr hv⟩

theorem small_charged_iff (hn : shrink L = L) :
    SmallChecks P L ∧ CountedVacuum B (decoded P L) ∧ Ward.Counted B (decoded P L) z y w ↔
      ChargedLaw L z y w (fun _ => True) := by
  rw [small_local_iff hn,← charged_law_iff B P,Charges]
  exact ⟨fun ⟨⟨h,hl⟩,hv,hw⟩ => ⟨h,hl,(counted_vacuum_iff B hl).mp hv,hw⟩,
    fun ⟨h,hl,hv,hw⟩ => ⟨⟨h,hl⟩,(counted_vacuum_iff B hl).mpr hv,hw⟩⟩

variable {B P}

theorem SmallChecks.charged (h : SmallChecks P L) (hn : shrink L = L)
    (hv : CountedVacuum B (decoded P L)) (hw : Ward.Counted B (decoded P L) z y w)
    (hs : Free.LatticeShort L) : ChargedLaw L z y w Interacting := by
  obtain ⟨g,hg,hi,he⟩ := hs.estimates (sampled_regular h.sampled).1
  have hc := (small_charged_iff B P hn).mp ⟨h,hv,hw⟩
  exact ((ward_limit_iff B).mpr hc).running fun hl ha =>
    hl.running_euclidean ha hg hi (by norm_num) he

end ChargeLimit.Reconstruction
