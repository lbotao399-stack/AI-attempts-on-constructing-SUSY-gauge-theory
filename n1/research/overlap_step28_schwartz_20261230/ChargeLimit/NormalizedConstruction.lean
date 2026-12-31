import ChargeLimit.OrderedCriterion
import ChargeLimit.Phase

/-! A measurable normalization for the actual operators on the
physical word domain, with the signed limits unchanged. The assertion
of measurability concerns the three complex coefficients only. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily) {R : QuantumTheory}

def parameters (a : Supersymmetry R) : Fit := ![a.z,a.y,a.w]

lemma laws_iff {W : IsWightman R} (x : Fit) :
    laws W x ↔ ∃ a : Supersymmetry (core R), parameters a = x := by
  rw [laws,CoreDomain.core_iff (base W),core,dif_pos W]
  constructor
  · rintro ⟨a,hz,hy,hw⟩
    refine ⟨a,funext ?_⟩
    intro i
    fin_cases i
    · exact hz
    · exact hy
    · exact hw
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl,rfl,rfl⟩

def Optimal (R : QuantumTheory) (x : Fit) : Prop :=
  (∃ a : Supersymmetry R, parameters a = x ∧ ∃ r : ℝ, 0 < r ∧ a.w = r) ∧
    ∀ a : Supersymmetry R, ‖x‖ ≤ ‖parameters a‖

include B in
theorem least_normalized {W : IsWightman R} {x : Fit} (hi : Interacting R)
    (h : laws W x) (hl : ∀ y, laws W y → ‖x‖ ≤ ‖y‖) :
    Optimal (core R) (normalize x) := by
  obtain ⟨a,ha⟩ := (laws_iff _).mp (normalize_laws B hi h)
  obtain ⟨hw,hn⟩ := normalized x h.w_ne
  refine ⟨⟨a,ha,‖x 2‖,norm_pos_iff.mpr h.w_ne,?_⟩,fun b => ?_⟩
  · exact (congrFun ha 2).trans hw
  · rw [hn]
    exact hl _ ((laws_iff _).mpr ⟨b,rfl⟩)

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
  {L : Regulators}

theorem Regulators.Realizes.optimal (h : L.Realizes P T)
    (he : (∫ s, statistic B (T s) ∂P) = 0) :
    ∃ x : S → Fit, Measurable x ∧ ∀ᵐ s ∂P, Optimal (core (T s)) (x s) := by
  haveI := h.probability
  have hs := (statistic_mean B h.sectors h.measurable).mp he
  obtain ⟨y,hy,hh⟩ := measurable_choice B hs h.measurable
  refine ⟨normalize ∘ y,normalize_measurable.comp hy,?_⟩
  filter_upwards [hh] with s hv
  obtain ⟨W,hi,hf,hl⟩ := hv
  exact least_normalized B hi hf hl

def NormalizedConstruction : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (T : S → QuantumTheory),
    L.Realizes P T ∧ ∃ x : S → Fit, Measurable x ∧ ∀ᵐ s ∂P, Optimal (T s) (x s)

include B in
theorem normalized_iff : Paper.SuperYangMills ↔ NormalizedConstruction := by
  constructor
  · intro h
    obtain ⟨L,S,m,P,T,hw,he⟩ := (criterion B).mp h
    exact ⟨L,S,m,P,fun s => core (T s),hw.restrict,hw.optimal B he⟩
  · rintro ⟨L,S,m,P,T,h,x,_,hx⟩
    refine ⟨L.c,L.N,L.a,L.β,L.Z,S,m,P,T,h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,
      h.probability,?_,h.limits⟩
    filter_upwards [h.sectors,hx] with s hs ho
    exact ⟨hs.1,hs.2,⟨ho.1.choose⟩⟩

end ChargeLimit.Ordered
