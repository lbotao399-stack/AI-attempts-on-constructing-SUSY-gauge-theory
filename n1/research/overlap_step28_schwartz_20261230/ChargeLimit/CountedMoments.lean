import ChargeLimit.CountedSigned
import ChargeLimit.MomentConstruction

/-! The exact target with signed cutoff limits tested on a fixed
countable family. Only the *regulator and mean* clauses have been
reduced here. The scalar moment axioms are unchanged. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS Tubes

variable (B : TestFamily)

def SampledConstruction : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    CountedSigned L P (fun s => euclidean (M s)) ∧
    (∀ᵐ s ∂P, MomentAxioms (M s) ∧ RunningTwoPoint (M s)) ∧
    (∫ s, dataScore B (euclidean (M s)) ∂P) = 0

theorem sampled_criterion : Paper.SuperYangMills ↔ SampledConstruction B := by
  rw [moment_criterion B]
  constructor
  · rintro ⟨L,S,ms,P,M,h,hw,he⟩
    exact ⟨L,S,ms,P,M,h.counted (hw.mono fun _ hs =>
      hs.1.reconstruct.1.regular.localLinear),hw,he⟩
  rintro ⟨L,S,ms,P,M,h,hw,he⟩
  exact ⟨L,S,ms,P,M,h.signed (hw.mono fun _ hs =>
    hs.1.reconstruct.1.regular.localLinear),hw,he⟩

end ChargeLimit.Ordered
