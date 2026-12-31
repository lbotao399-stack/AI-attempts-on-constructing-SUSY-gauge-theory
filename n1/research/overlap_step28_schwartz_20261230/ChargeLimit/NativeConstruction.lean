import ChargeLimit.RotationCriterion

/-! Replace the two real-edge axioms in the canonical scheme by
countably many comparisons at strictly ordered Euclidean times. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Reconstruction
open Ordered GNS Coordinates Reflection Rotation Physical Tubes
variable {P : ∀ k, Patch k} {L : Regulators} {z y w : ℂ}

structure EuclideanChecks (P : ∀ k, Patch k) (L : Regulators) : Prop where
  sampled : Sampled P L
  normalized : ∀ᶠ n in atTop, L.denominator n ≠ 0
  reflected : AsymptoticReflection L
  charts : ChartTests L

theorem euclidean_checks_iff : EuclideanChecks P L ↔ SchemeChecks P L := by
  constructor
  · exact fun h => ⟨h.sampled,h.normalized,h.reflected,h.charts.rows h.sampled⟩
  exact fun h => ⟨h.sampled,h.normalized,h.reflected,(rotation_iff h.sampled).mpr h.rows⟩

theorem euclidean_local_iff (hn : shrink L = L) :
    EuclideanChecks P L ↔ Sampled P L ∧ LocalMoments (decoded P L) :=
  euclidean_checks_iff.trans (scheme_checks_iff hn)

theorem EuclideanChecks.spectral (h : EuclideanChecks P L) (hn : shrink L = L) :
    SpectralMoments L.table.moment := (euclidean_checks_iff.mp h).spectral hn

variable (P) (B : TestFamily)

theorem euclidean_bounded_iff (hn : shrink L = L) :
    EuclideanChecks P L ∧ VacuumBounds (decoded P L) ↔ BoundedLimit L := by
  rw [euclidean_checks_iff,scheme_bounded_iff P hn]

theorem euclidean_charged_iff (hn : shrink L = L) :
    EuclideanChecks P L ∧ VacuumBounds (decoded P L) ∧ Ward.Counted B (decoded P L) z y w ↔
      ChargedLaw L z y w (fun _ => True) := by
  rw [euclidean_checks_iff,scheme_charged_iff B P hn]

variable {P}

theorem Sampled.from_charts (h : Sampled P L) (hn : shrink L = L)
    (hp : AsymptoticReflection L) (ha : ChartTests L) (hv : VacuumBounds (decoded P L))
    (hs : Free.LatticeShort L) (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.from_comparison B hn hp (ha.rows h) hv hs hw

end ChargeLimit.Reconstruction
