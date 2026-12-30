import XuGap.ForwardRare
import XuGap.ForwardRecorded

/-!
# An estimate propagated through a finite chronology

The two measures compared can both have mass different from one.
In particular a comparison of sea probabilities alone does not
supply the hypothesis below.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {S X T : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace T]

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (H : Law r.geometry.n S)
    (Y : Output r.geometry.n S) (p : S → X) (ε : ℝ)

structure Comparison : Prop where
  nonneg : 0 ≤ m
  le_one : m ≤ 1
  record : Measurable p
  estimate : DualBound (retain r H Y p m) (retain r H Y p 0) ε

variable {r m H Y p ε} (h : Comparison r m H Y p ε)
include h

theorem Comparison.map {q : X → T} (hq : Measurable q) :
    Comparison r m H Y (q ∘ p) ε :=
  ⟨h.nonneg,h.le_one,hq.comp h.record,((first r H Y p h.record).map hq).transfer
    h.nonneg h.le_one le_rfl zero_le_one h.estimate⟩

theorem Comparison.draw (ν : Measure T) [IsProbabilityMeasure ν] :
    Comparison r m (H.draw ν) (Y.read Prod.fst measurable_fst) (Prod.map p id) ε :=
  ⟨h.nonneg,h.le_one,(h.record.comp measurable_fst).prodMk measurable_snd,
    ((first r H Y p h.record).draw ν).transfer
      h.nonneg h.le_one le_rfl zero_le_one h.estimate⟩

theorem Comparison.rare {E : Set X} (he : MeasurableSet E) :
    let A := p ⁻¹' E
    (sea r H m).real A ≤ (∫ s in A, physicalNorm r H Y m s ∂H.μ) ∧
    (∫ s in A, physicalNorm r H Y m s ∂H.μ) ≤ ∫ s in A, insertedNorm r H Y m s ∂H.μ ∧
    (∫ s in A, insertedNorm r H Y m s ∂H.μ) ≤ (envelope r H Y m).real A ∧
    (envelope r H Y m).real A ≤ (envelope r H Y 0).real A + ε :=
  (first r H Y p h.record).rare h.nonneg h.le_one h.estimate he

theorem Comparison.weaken {δ : ℝ} (hd : ε ≤ δ) : Comparison r m H Y p δ := by
  refine ⟨h.nonneg,h.le_one,h.record,?_⟩
  intro f M hm hf hb
  exact (h.estimate f M hm hf hb).trans (mul_le_mul_of_nonneg_left hd hm)

#print axioms XuGap.Forward.Comparison
#print axioms XuGap.Forward.Comparison.map
#print axioms XuGap.Forward.Comparison.draw
#print axioms XuGap.Forward.Comparison.rare
#print axioms XuGap.Forward.Comparison.weaken

end XuGap.Forward
