import ChargeLimit.ScalarConstruction

/-! Single-sector specialization. This direction makes no claim that
every target has a single-vacuum realization of its unseparated table. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered.Regulators
open Physical
variable (L : Regulators)

def correlation {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (n : ℕ) : ℂ :=
  latticeCorrelation (N:=L.N n) (L.a n) (L.β n) L.c (L.Z n) l f

structure Converges : Prop where
  cutoff : IsCutoff L.c
  positive : ∀ n, 0 < L.a n
  spacing : Tendsto L.a atTop (𝓝 0)
  period : Tendsto (fun n => (L.N n : ℝ) * L.a n) atTop atTop
  coupling : Tendsto L.β atTop atTop
  parity : ∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → L.Z n l m = 0
  cauchy : ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    CauchySeq (L.correlation l f)

def LimitOf (T : QuantumTheory) : Prop :=
  ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    Tendsto (L.correlation l f) atTop (𝓝 (T.schwinger l f))

variable {L} (h : L.Converges)

lemma LimitOf.agrees {T : QuantumTheory} (ht : L.LimitOf T) (k : ℕ) :
    Agrees L.table (sector T) k :=
  fun l f hf => (ht l f hf).limUnder_eq

include h

theorem Converges.limit {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ))
    (hf : TimeOrdered f) : Tendsto (L.correlation l f) atTop (𝓝 (L.table.get l f)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (h.cauchy l f hf)
  rw [show L.table.get l f = x from hx.limUnder_eq]
  exact hx

theorem Converges.signed : SignedLimits L (Measure.dirac ()) (fun _ => L.table) where
  cutoff := h.cutoff
  positive := h.positive
  spacing := h.spacing
  period := h.period
  coupling := h.coupling
  parity := h.parity
  probability := inferInstance
  limits l f hf := by
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,probReal_univ,one_smul]
    exact h.limit l f hf

theorem Converges.one_iff (B : TestFamily) :
    (PhysicalData L.table ∧ Passes B (measurements B L.table)) ↔
      ∃ T, ValidSector T ∧ L.LimitOf T := by
  rw [← defect_zero]
  change PhysicalData L.table ∧ dataScore B L.table = 0 ↔ _
  rw [valid_iff]
  constructor
  · rintro ⟨T,hT,ha⟩
    refine ⟨T,hT,fun {_} l f hf => ?_⟩
    rw [← show L.table.get l f = T.schwinger l f from ha _ l f hf]
    exact h.limit l f hf
  · rintro ⟨T,hT,ht⟩
    exact ⟨T,hT,ht.agrees⟩

theorem Converges.construct (B : TestFamily) (hs : PhysicalData L.table)
    (hp : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  refine h.signed.construct B (Eventually.of_forall fun _ => hs) ?_
  have he : dataScore B L.table = 0 := (defect_zero _ _).mpr hp
  simp [he]

end ChargeLimit.Ordered.Regulators
