import ChargeLimit.LocalDecode
import ChargeLimit.WardModels
import ChargeLimit.BoundedConstruction

/-! Fixed-coefficient charged laws from sampled data. The guessed
moment list and the all-order comparison with a prescribed transform
have disappeared. Regularity is a consequence of the numerical bounds. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Reconstruction
open Physical Ordered GNS Tubes

theorem patches_exist : Nonempty (∀ k, Patch k) := by
  have h (k : ℕ) : Nonempty (Patch k) := by
    let x : Points k := fun i => WithLp.toLp 2 fun _ => -(i.val:ℝ)
    have hx : x ∈ chamber k := by
      intro i j hij
      exact neg_lt_neg (Nat.cast_lt.mpr hij)
    obtain ⟨P,_⟩ := patch_exists isOpen_univ ⟨x,Set.mem_univ _,hx⟩
    exact ⟨P⟩
  exact ⟨fun k => Classical.choice (h k)⟩

variable (B : TestFamily) (P : ∀ k, Patch k) {L : Regulators} {z y w : ℂ}

theorem sampled_bounded : Sampled P L ∧ LawTests (decoded P L) ↔ BoundedLimit L := by
  constructor
  · rintro ⟨h,hb⟩
    rw [h.decoded_eq] at hb
    obtain ⟨hc,hr⟩ := sampled_regular h
    exact ⟨hc,hr,hb⟩
  intro h
  have hc := (sampled_iff P).mpr ⟨h.converges,envelope_of_spectral h.regular h.tests.1⟩
  exact ⟨hc,hc.decoded_eq.symm ▸ h.tests⟩

def Charges (L : Regulators) (z y w : ℂ) : Prop :=
  Sampled P L ∧ LocalMoments (decoded P L) ∧ VacuumBounds (decoded P L) ∧
    Ward.Counted B (decoded P L) z y w

theorem charges_iff : Charges B P L z y w ↔ WardLimit B L z y w := by
  rw [ward_table B]
  constructor
  · rintro ⟨h,hl,hv,hw⟩
    have ht := (Ward.counted_iff B hl).mp hw
    exact ⟨(sampled_bounded P).mp ⟨h,ht.spectral hl,hv⟩,h.decoded_eq ▸ ht⟩
  rintro ⟨h,hw⟩
  obtain ⟨hc,hb⟩ := (sampled_bounded P).mpr h
  exact ⟨hc,⟨hb.1.fields,hb.1.invariant⟩,hb.2,hc.decoded_eq.symm ▸ hw.counted B⟩

theorem charged_law_iff : Charges B P L z y w ↔ ChargedLaw L z y w (fun _ => True) :=
  (charges_iff B P).trans (ward_limit_iff B)

variable {P B}

theorem Charges.construct (h : Charges B P L z y w) {g : Test} (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) : Paper.SuperYangMills :=
  ((charges_iff B P).mp h).construct hg hi he

theorem Sampled.construct (h : Sampled P L) (hb : LawTests (decoded P L)) {g : Test}
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g)
    (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  bounded_suffices B ((sampled_bounded P).mp ⟨h,hb⟩) hg hi he hw

theorem CountedBounds.construct (h : CountedBounds L) (hs : L.Scaling) (hp : Free.LatticeShort L)
    (hc : ∀ σ : ℕ → ℕ, StrictMono σ → (L.along σ).Converges → Envelope (L.along σ).table →
      LawTests (L.along σ).table.moment ∧ Passes B (measurements B (L.along σ).table)) :
    Paper.SuperYangMills := by
  obtain ⟨σ,hσ,ht,he⟩ := h.extract hs
  obtain ⟨hb,hw⟩ := hc _ hσ ht he
  exact Free.construct_bounded B ⟨ht,he.regular,hb⟩ (hp.along hσ.tendsto_atTop) hw

end ChargeLimit.Reconstruction
