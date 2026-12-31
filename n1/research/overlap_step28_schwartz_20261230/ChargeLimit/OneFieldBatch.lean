import ChargeLimit.OneFieldAttainment

/-! Sectorwise criterion with countably many six-entry numerical tests. A fit, and even an exceptional null set, may change with the batch and the tolerance. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

def Batch (B : TestFamily) (m : Word → ℂ) : Prop :=
  LocalMoments m ∧ Ergodic (entry m) ∧ RunningTwoPoint m ∧ Approx B (Screen.clip m)

theorem batch_iff : Batch B m ↔ Flat B m := by
  constructor
  · rintro ⟨hl,he,hr,ha⟩
    obtain ⟨a,b,c,ht⟩ := (approximate_iff B hl he hr.1).mp ha
    exact ⟨hl,he,hr,a,b,c,(finite_iff hl B).mpr ht⟩
  rintro ⟨hl,he,hr,a,b,c,h⟩
  exact ⟨hl,he,hr,h.approx⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {M : S → Word → ℂ}

def Batches (B : TestFamily) (P : Measure S) (M : S → Word → ℂ) : Prop :=
  (∀ᵐ s ∂P, LocalMoments (M s) ∧ Ergodic (entry (M s)) ∧ RunningTwoPoint (M s)) ∧
  ∀ (a : Small B) (n : ℕ), ∀ᵐ s ∂P, ∃ q : RationalFit,
    ∀ c ∈ a.val, ‖atFit (Screen.clip (M s)) c (rationalFit q)‖ < 1/((n:ℝ)+1)

theorem batches_iff : Batches B P M ↔ ∀ᵐ s ∂P, Flat B (M s) := by
  haveI : Countable (Small B) := by unfold Small; infer_instance
  simp only [Batches,← ae_all_iff,← batch_iff,Batch,Approx]
  constructor
  · rintro ⟨ha,hb⟩
    filter_upwards [ha,hb] with s hu hv
    exact ⟨hu.1,hu.2.1,hu.2.2,hv⟩
  intro h
  exact ⟨h.mono fun _ a => ⟨a.1,a.2.1,a.2.2.1⟩,h.mono fun _ a => a.2.2.2⟩

def BatchConstruction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    SignedLimits L P (fun s => Tubes.euclidean (M s)) ∧ Batches B P M

theorem batch_criterion (B : TestFamily) : Paper.SuperYangMills ↔ BatchConstruction B := by
  rw [scalar_criterion B]
  unfold ScalarConstruction BatchConstruction
  simp only [batches_iff]

end ChargeLimit.OneField
