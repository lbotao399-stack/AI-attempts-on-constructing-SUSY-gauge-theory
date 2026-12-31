import ChargeLimit.OneFieldShort
import ChargeLimit.IntrinsicWords

/-! All local identities, ergodicity, running, and the short vacuum and single-letter tests suffice before any all-order spectral hypothesis. Different sectors may use different triples. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Tubes

def Checks (B : TestFamily) (m : Word → ℂ) :=
  let a := Intrinsic.canonical B (Tubes.euclidean m)
  LocalMoments m ∧ Ergodic (entry m) ∧ RunningTwoPoint m ∧ a.regular ∧
    Prior B (Screen.clip m) a.z a.y (a.w:ℂ)

theorem checks_iff : Checks B m ↔ Intrinsic.WordTests B m := by
  constructor
  · rintro ⟨hl,he,hr,hg,h⟩
    exact ⟨hl,he,hr,hg,((clipped hl B).mp h).counted B⟩
  rintro ⟨hl,he,hr,hg,h⟩
  exact ⟨hl,he,hr,hg,(clipped hl B).mpr ((Ward.counted_iff B hl).mp h)⟩

theorem Checks.spectrum (h : Checks B m) : SpectralMoments m :=
  (checks_iff.mp h).axioms.toSpectralMoments

def Construction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    SignedLimits L P (fun s => Tubes.euclidean (M s)) ∧ ∀ᵐ s ∂P, Checks B (M s)

theorem criterion (B : TestFamily) : Paper.SuperYangMills ↔ Construction B := by
  rw [Intrinsic.word_criterion B]
  unfold Construction Intrinsic.WordConstruction
  simp only [checks_iff]

variable {L : Regulators}

theorem aggregate (B : TestFamily) : WardLimit B L z y w ↔
    L.Converges ∧ ∃ m : Word → ℂ, LocalMoments m ∧ VacuumBounds m ∧
      Prior B (Screen.clip m) z y w ∧ ∀ k, Agrees L.table (Tubes.euclidean m) k := by
  constructor
  · rintro ⟨hc,m,hl,hb,hw,ha⟩
    exact ⟨hc,m,hl,hb,(clipped hl B).mpr ((Ward.counted_iff B hl).mp hw),ha⟩
  rintro ⟨hc,m,hl,hb,hw,ha⟩
  exact ⟨hc,m,hl,hb,((clipped hl B).mp hw).counted B,ha⟩

end ChargeLimit.OneField
