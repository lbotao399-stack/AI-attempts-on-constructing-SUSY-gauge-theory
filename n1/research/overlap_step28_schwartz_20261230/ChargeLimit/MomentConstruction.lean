import ChargeLimit.MomentAxioms
import ChargeLimit.RunningConstruction

/-! An equivalent construction problem on scalar word functions alone.
Analytic continuation, boundary values, field operators and common domains
are outputs. The signed lattice limit is still a premise at every order. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical GNS Tubes
variable {S : Type} [MeasurableSpace S] {P : Measure S}
  {L : Regulators} {D E : S → Data}

theorem SignedLimits.congr (h : SignedLimits L P D)
    (ha : ∀ᵐ s ∂P, ∀ k, Agrees (D s) (E s) k) : SignedLimits L P E := by
  refine ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,h.probability,?_⟩
  intro k l f hf
  have he : (fun s => (D s).get l f) =ᵐ[P] fun s => (E s).get l f :=
    ha.mono fun _ ht => ht k l f hf
  rw [← integral_congr_ae he]
  exact ⟨(h.limits l f hf).1.congr he,(h.limits l f hf).2⟩

variable (B : TestFamily)

def MomentConstruction : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    SignedLimits L P (fun s => euclidean (M s)) ∧
    (∀ᵐ s ∂P, MomentAxioms (M s) ∧ RunningTwoPoint (M s)) ∧
    (∫ s, dataScore B (euclidean (M s)) ∂P) = 0

theorem moment_criterion : Paper.SuperYangMills ↔ MomentConstruction B := by
  rw [running_criterion B]
  constructor
  · rintro ⟨L,S,ms,P,D,h,hw,he⟩
    have ha := hw.mono fun _ hs => euclidean_agrees hs.1
    refine ⟨L,S,ms,P,fun s => (D s).moment,h.congr ha,
      hw.mono (fun _ hs => ⟨moment_axioms hs.1,hs.2⟩),?_⟩
    exact (integral_congr_ae (ha.mono fun _ hs =>
      congrArg (defect B) (measurements_eq B (fun k _ => hs k)))).symm.trans he
  rintro ⟨L,S,ms,P,M,h,hw,he⟩
  refine ⟨L,S,ms,P,_,h,?_,he⟩
  filter_upwards [hw] with s hs
  obtain ⟨hW,hm⟩ := hs.1.reconstruct
  exact ⟨hW,hm.symm ▸ hs.2⟩

end ChargeLimit.Ordered
