import SelectedSector.OddEvent

/-! Take a measurable subset without loss of mass, and retain
an exact test on arbitrary measurable central cells. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} {P Q : Λ → Prop}

theorem trim_event (hm : NullMeasurableSet {l | P l} μ) (hp : 0 < μ {l | P l})
    (he : ∀ᵐ l ∂μ, Q l) :
    ∃ A : Set Λ, MeasurableSet A ∧ 0 < μ A ∧ (∀ l ∈ A, P l ∧ Q l) ∧
      ∀ B, MeasurableSet B → ((∀ᵐ l ∂μ.restrict B, ¬P l) ↔ μ (B ∩ A) = 0) := by
  have hh : {l | P l ∧ Q l} =ᵐ[μ] {l | P l} := by
    filter_upwards [he] with l hl
    exact propext (and_iff_left hl)
  obtain ⟨A,hA,hM,ha⟩ := (hm.congr hh.symm).exists_measurable_subset_ae_eq
  have hk := ha.trans hh
  refine ⟨A,hM,by rw [measure_congr hk]; exact hp,fun _ hl => hA hl,?_⟩
  intro B hB
  have hf : (B ∩ {l | P l} : Set Λ) =ᵐ[μ] (B ∩ A : Set Λ) := by
    filter_upwards [hk] with l hl
    change (l ∈ B ∧ P l) = (l ∈ B ∧ l ∈ A)
    rw [show (l ∈ A) = P l from hl]
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.restrict_apply' hB,inter_comm,measure_congr hf]

#print axioms XuGap.SelectedSector.trim_event
end XuGap.SelectedSector
