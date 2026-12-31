import ChargeLimit.OneFieldTarget
import ChargeLimit.OneFieldSystem

/-! An exact sectorwise construction criterion with no spectral input, fixed common coefficients, or choice of Hilbert realization. The charge tests involve only finite algebraic combinations of moments through order six. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Tubes

def Flat (B : TestFamily) (m : Word → ℂ) :=
  LocalMoments m ∧ Ergodic (entry m) ∧ RunningTwoPoint m ∧
    ∃ z y w : ℂ, Algebra B (Screen.clip m) z y w

theorem flat_iff : Flat B m ↔ Intrinsic.WordTests B m := by
  constructor
  · rintro ⟨hl,he,hr,z,y,w,ha⟩
    have hw := (finite_iff hl B).mp ha
    have hm : MomentAxioms m := ⟨hw.spectral hl,he⟩
    obtain ⟨hd,hf⟩ := hm.reconstruct
    apply (Intrinsic.word_iff B m).mpr
    refine ⟨hm,(Intrinsic.normalized_iff B _).mpr ?_⟩
    apply (running_valid_iff B _).mpr
    rw [← hf] at hw hr
    obtain ⟨T,W,⟨a,_⟩,ht⟩ := (charged_iff _).mp ⟨hd,hw⟩
    exact ⟨T,⟨W,(interacting_iff_two W a).mpr ((moment_of_agrees W ht) ▸ hr),⟨a⟩⟩,ht⟩
  rintro ⟨hl,he,hr,_,hw⟩
  exact ⟨hl,he,hr,_,_,_,(finite_iff hl B).mpr ((Ward.counted_iff B hl).mp hw)⟩

def ScalarConstruction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    SignedLimits L P (fun s => Tubes.euclidean (M s)) ∧ ∀ᵐ s ∂P, Flat B (M s)

theorem scalar_criterion (B : TestFamily) : Paper.SuperYangMills ↔ ScalarConstruction B := by
  rw [Intrinsic.word_criterion B]
  unfold ScalarConstruction Intrinsic.WordConstruction
  simp only [flat_iff]

variable {L : Regulators}

theorem common (B : TestFamily) : WardLimit B L z y w ↔
    L.Converges ∧ ∃ m : Word → ℂ, LocalMoments m ∧ VacuumBounds m ∧
      Algebra B (Screen.clip m) z y w ∧ ∀ k, Agrees L.table (Tubes.euclidean m) k := by
  constructor
  · rintro ⟨hc,m,hl,hb,hw,ha⟩
    exact ⟨hc,m,hl,hb,(finite_iff hl B).mpr ((Ward.counted_iff B hl).mp hw),ha⟩
  rintro ⟨hc,m,hl,hb,hw,ha⟩
  exact ⟨hc,m,hl,hb,((finite_iff hl B).mp hw).counted B,ha⟩

end ChargeLimit.OneField
