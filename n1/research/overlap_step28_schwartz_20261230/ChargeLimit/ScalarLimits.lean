import ChargeLimit.NumericModel
import ChargeLimit.InteractionNumbers
import ChargeLimit.DataError

/-! The lattice statement with scalar sector data. We take no
operator-valued measurable selections. The limits concern the original
signed, normalized correlations for every order. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
open Physical

structure SignedLimits (L : Regulators) {S : Type} [MeasurableSpace S]
    (P : Measure S) (D : S → Data) : Prop where
  cutoff : IsCutoff L.c
  positive : ∀ n, 0 < L.a n
  spacing : Tendsto L.a atTop (𝓝 0)
  period : Tendsto (fun n => (L.N n : ℝ) * L.a n) atTop atTop
  coupling : Tendsto L.β atTop atTop
  parity : ∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → L.Z n l m = 0
  probability : IsProbabilityMeasure P
  limits : ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    Integrable (fun s => (D s).get l f) P ∧
    Tendsto (fun n => latticeCorrelation (N:=L.N n) (L.a n) (L.β n) L.c (L.Z n) l f)
      atTop (𝓝 (∫ s, (D s).get l f ∂P))

def PhysicalData (D : Data) : Prop := WightmanData D ∧ InteractionNumbers D.moment

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
  {L : Regulators} {D : S → Data}

theorem Regulators.Realizes.signed (h : L.Realizes P T) :
    SignedLimits L P (fun s => sector (T s)) :=
  ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,h.probability,h.limits⟩

theorem physical_iff (D : Data) : PhysicalData D ↔
    ∃ T : QuantumTheory, (IsWightman T ∧ Interacting T) ∧ ∀ k, Agrees D (sector T) k := by
  constructor
  · rintro ⟨h,hi⟩
    let W := h.wightman h.energy
    refine ⟨h.model,⟨W,(interacting_iff (kin W)).mpr ?_⟩,h.agrees⟩
    rw [h.number]
    exact hi
  · rintro ⟨R,⟨W,hi⟩,ha⟩
    refine ⟨numbers_of_sector W ha,?_⟩
    have hm : D.moment = vacuumNumber (kin W) := funext fun w =>
      ((ha w.length).moment w).trans (sector_moment W w)
    rw [hm]
    exact (interacting_iff (kin W)).mp hi

theorem Regulators.Realizes.physical (h : L.Realizes P T) :
    ∀ᵐ s ∂P, PhysicalData (sector (T s)) :=
  h.sectors.mono fun s hs => (physical_iff _).mpr ⟨T s,hs,fun _ _ _ _ => rfl⟩

def Matches (P : Measure S) (D : S → Data) (T : S → QuantumTheory) : Prop :=
  ∀ᵐ s ∂P, ∀ k, Agrees (D s) (sector (T s)) k

theorem SignedLimits.realizes (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s)) (hm : Matches P D T) :
    L.Realizes P T := by
  refine ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,h.probability,hs,?_⟩
  intro k l f hf
  have he : (fun s => (D s).get l f) =ᵐ[P] fun s => (T s).schwinger l f :=
    hm.mono fun _ ht => ht k l f hf
  rw [← integral_congr_ae he]
  exact ⟨(h.limits l f hf).1.congr he,(h.limits l f hf).2⟩

theorem SignedLimits.reconstruct (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, PhysicalData (D s)) :
    ∃ T : S → QuantumTheory, L.Realizes P T ∧ Matches P D T := by
  classical
  haveI := h.probability
  obtain ⟨s₀,hs₀⟩ := hs.exists
  let T := fun s => if hw : WightmanData (D s) then hw.model else hs₀.1.model
  have hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s) := by
    filter_upwards [hs] with s hgood
    rw [show T s = hgood.1.model from dif_pos hgood.1]
    refine ⟨hgood.1.wightman hgood.1.energy,(interacting_iff (kinBase hgood.1.baseModel)).mpr ?_⟩
    rw [hgood.1.number]
    exact hgood.2
  have hm : Matches P D T := by
    filter_upwards [hs] with s hgood
    rw [show T s = hgood.1.model from dif_pos hgood.1]
    exact hgood.1.agrees
  exact ⟨T,h.realizes hw hm,hm⟩

end ChargeLimit.Ordered
