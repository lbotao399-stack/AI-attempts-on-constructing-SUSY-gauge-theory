import ChargeLimit.ScalarLimits

/-! Scalar characterization of Paper.SuperYangMills.

The all-order signed limits and the sector tests remain obligations.
There is no Hilbert space, domain, continuation, current coefficient,
supercharge or choice of a representative of a null vector among the
witnesses of ScalarConstruction. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily)

theorem supersymmetry_iff {D : Data} (h : PhysicalData D) :
    dataScore B D = 0 ↔ Nonempty (Supersymmetry h.1.model) := by
  let W := h.1.wightman h.1.energy
  have hi : Interacting h.1.model := by
    rw [interacting_iff (kin W),h.1.number]
    exact h.2
  rw [dataScore_eq B (T:=h.1.model) (fun k _ => h.1.agrees k),statistic_zero B W hi]
  constructor
  · rintro ⟨z,y,w,hw⟩
    obtain ⟨a,_⟩ := (ward_iff (W:=h.1.baseModel) h.1.words).mp hw
    exact ⟨a⟩
  · rintro ⟨a⟩
    exact ⟨a.z,a.y,a.w,CoreDomain.necessary (base W) a⟩

theorem valid_iff (D : Data) : PhysicalData D ∧ dataScore B D = 0 ↔
    ∃ T : QuantumTheory, ValidSector T ∧ ∀ k, Agrees D (sector T) k := by
  constructor
  · rintro ⟨h,he⟩
    let W := h.1.wightman h.1.energy
    have hi : Interacting h.1.model := by
      rw [interacting_iff (kin W),h.1.number]
      exact h.2
    exact ⟨h.1.model,⟨W,hi,(supersymmetry_iff B h).mp he⟩,h.1.agrees⟩
  · rintro ⟨T,⟨W,hi,⟨a⟩⟩,ha⟩
    refine ⟨(physical_iff D).mpr ⟨T,⟨W,hi⟩,ha⟩,?_⟩
    rw [dataScore_eq B (T:=T) (fun k _ => ha k),statistic_zero B W hi]
    exact ⟨a.z,a.y,a.w,CoreDomain.necessary (base W) a⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
  {T : S → QuantumTheory} {L : Regulators}

theorem Matches.score (h : Matches P D T) :
    (fun s => dataScore B (D s)) =ᵐ[P] fun s => statistic B (T s) :=
  h.mono fun _ hs => dataScore_eq B (fun k _ => hs k)

theorem SignedLimits.integrable_score (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, PhysicalData (D s)) : Integrable (fun s => dataScore B (D s)) P := by
  haveI := h.probability
  obtain ⟨T,ht,hm⟩ := h.reconstruct hs
  exact (integrable_statistic B (ht.sectors.mono fun _ => And.left) ht.measurable).congr
    (hm.score B).symm

theorem SignedLimits.zero_iff (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, PhysicalData (D s)) :
    (∫ s, dataScore B (D s) ∂P) = 0 ↔ ∀ᵐ s ∂P, dataScore B (D s) = 0 := by
  have hn : 0 ≤ᵐ[P] fun s => dataScore B (D s) :=
    Eventually.of_forall fun _ => (defect_bounds _ _).1
  exact integral_eq_zero_iff_of_nonneg_ae hn (h.integrable_score B hs)

theorem SignedLimits.construct (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, PhysicalData (D s)) (he : (∫ s, dataScore B (D s) ∂P) = 0) :
    Paper.SuperYangMills := by
  obtain ⟨T,ht,hm⟩ := h.reconstruct hs
  exact (criterion B).mpr ⟨L,S,_,P,T,ht,(integral_congr_ae (hm.score B)).symm.trans he⟩

def ScalarConstruction : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (D : S → Data),
    SignedLimits L P D ∧ (∀ᵐ s ∂P, PhysicalData (D s)) ∧ (∫ s, dataScore B (D s) ∂P) = 0

theorem scalar_criterion : Paper.SuperYangMills ↔ ScalarConstruction B := by
  constructor
  · intro h
    obtain ⟨L,S,m,P,T,ht,he⟩ := (criterion B).mp h
    exact ⟨L,S,m,P,fun s => sector (T s),ht.signed,ht.physical,he⟩
  · rintro ⟨L,S,m,P,D,h,hs,he⟩
    exact h.construct B hs he

end ChargeLimit.Ordered
