import ChargeLimit.TwoFit

/-! Scalar construction with no additional four-point assumption.
There is no sectorwise measurability hypothesis for the fits, and no
integrability hypothesis for continued functions. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
  {D : S → Data} {T : S → QuantumTheory} {L : Regulators}

theorem SignedLimits.models (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s)) :
    ∃ R : S → QuantumTheory, (∀ᵐ s ∂P, IsWightman (R s)) ∧ Matches P D R := by
  classical
  haveI := h.probability
  obtain ⟨s₀,h₀⟩ := hw.exists
  let R := fun s => if hs : WightmanData (D s) then hs.model else h₀.model
  refine ⟨R,?_,?_⟩
  · filter_upwards [hw] with s hs
    rw [show R s = hs.model from dif_pos hs]
    exact hs.wightman hs.energy
  · filter_upwards [hw] with s hs
    rw [show R s = hs.model from dif_pos hs]
    exact hs.agrees

theorem SignedLimits.ordered (h : SignedLimits L P D)
    (hm : Matches P D T) : OrderedMeasurable P T := by
  intro k _ l f hf
  exact (h.limits l f hf).1.aestronglyMeasurable.congr (hm.mono fun _ hs => hs k l f hf)

theorem SignedLimits.zero_of_wightman (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s)) :
    (∫ s, dataScore B (D s) ∂P) = 0 ↔ ∀ᵐ s ∂P, dataScore B (D s) = 0 := by
  haveI := h.probability
  obtain ⟨R,hr,hm⟩ := h.models hw
  have hi := (integrable_statistic B hr (h.ordered hm)).congr (hm.score B).symm
  have hn : 0 ≤ᵐ[P] fun s => dataScore B (D s) :=
    Eventually.of_forall fun _ => (defect_bounds _ _).1
  exact integral_eq_zero_iff_of_nonneg_ae hn hi

theorem SignedLimits.running_construct (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, RunningData (D s)) (he : (∫ s, dataScore B (D s) ∂P) = 0) :
    Paper.SuperYangMills := by
  apply h.construct B _ he
  filter_upwards [hs,(h.zero_of_wightman B (hs.mono fun _ => And.left)).mp he] with s hw hz
  exact physical_of_score B hw hz

def RunningConstruction : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (D : S → Data),
    SignedLimits L P D ∧ (∀ᵐ s ∂P, RunningData (D s)) ∧ (∫ s, dataScore B (D s) ∂P) = 0

theorem running_criterion : Paper.SuperYangMills ↔ RunningConstruction B := by
  constructor
  · intro h
    obtain ⟨L,S,m,P,D,ht,hs,he⟩ := (scalar_criterion B).mp h
    exact ⟨L,S,m,P,D,ht,hs.mono (fun _ hu => ⟨hu.1,hu.2.1⟩),he⟩
  · rintro ⟨L,S,m,P,D,h,hs,he⟩
    exact h.running_construct B hs he

end ChargeLimit.Ordered
