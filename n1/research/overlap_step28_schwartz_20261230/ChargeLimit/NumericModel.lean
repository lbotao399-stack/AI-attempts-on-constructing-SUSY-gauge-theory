import ChargeLimit.CoreNumbers

/-! Reconstruct a Wightman sector from ordered scalar tests alone.
The theorem is an equivalence for the exact target, including its
boundary and spectrum clauses. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Ordered
open Physical GNS

structure BasicData (D : Data) : Prop where
  regular : Ordered.Regular D
  numbers : CoreNumbers D.moment

structure WightmanData (D : Data) : Prop extends BasicData D where
  energy : EnergyNumbers (entry D.moment)

variable {D E : Data} {T : QuantumTheory}

lemma Regular.congr (h : Regular E) (ha : ∀ k, Agrees D E k) : Regular D where
  provides l := by
    rw [(ha _).extension l]
    exact ⟨(h.provides l).1,fun f hf => (ha _ l f hf).trans ((h.provides l).2 f hf)⟩
  boundary l f := by
    have hm : D.moment = E.moment := funext fun w => (ha w.length).moment w
    have he : D.smeared l f = E.smeared l f := by
      funext ε
      rw [Data.smeared,Data.smeared,(ha _).extension l]
    rw [he,hm,(ha _).extension l]
    exact h.boundary l f

theorem numbers_of_sector (W : IsWightman T) (ha : ∀ k, Agrees D (sector T) k) :
    WightmanData D := by
  have hm : D.moment = vacuumNumber (kin W) := funext fun w =>
    ((ha w.length).moment w).trans (sector_moment W w)
  refine ⟨⟨(regular W).congr ha,?_⟩,?_⟩
  · rw [hm]
    exact Realization.core (prior_data W)
  · rw [hm]
    exact Realization.energy (base W) W.spectrum

namespace BasicData
variable (h : BasicData D)

def space : GNS.Space (entry D.moment) := hilbert h.numbers.positive
def model := h.space.theory h.numbers.invariant D

lemma agrees (k : ℕ) : Agrees D (sector h.model) k :=
  h.space.agrees h.numbers.invariant D h.regular k

lemma baseModel : SectorBase h.model :=
  h.space.prior h.numbers.invariant D (h.numbers.fields h.regular)

lemma words : WordCore h.baseModel := h.space.canonical h.numbers.invariant D (h.numbers.fields h.regular)

lemma number (V : Kinematics h.model) : vacuumNumber V = D.moment :=
  funext fun w => h.space.moment h.numbers.invariant D V w

theorem pre : PreTheory h.model where
  toSectorBase := h.baseModel
  vacuum_unit := h.space.vacuum_unit h.numbers.unit
  vacuum_unique := (h.space.unique_iff h.numbers.invariant h.numbers.unit).mp h.numbers.ergodic
  antisymmetric ρ σ α f v := DFunLike.congr_fun
    (h.space.antisymmetric (h.numbers.fields h.regular) ρ σ α f) v
  analytic l := (h.regular.provides l).1
  boundary l f := by
    obtain ⟨hi,hl⟩ := h.regular.boundary l f
    refine ⟨hi,?_⟩
    let w := List.ofFn fun j => (l j,f j)
    have he : D.moment w = ⟪h.model.vacuum,h.model.word w (vacuum (kinBase h.baseModel))⟫_ℂ := by
      rw [← h.number (kinBase h.baseModel),vacuumNumber,vec,product_word]
    rw [he] at hl
    exact hl

theorem wightman (hp : EnergyNumbers (entry D.moment)) : IsWightman h.model := by
  apply h.pre.complete
  apply Realization.spectrum h.baseModel h.words
  rw [h.number]
  exact hp

end BasicData

theorem reconstruct_iff (D : Data) : WightmanData D ↔
    ∃ T : QuantumTheory, IsWightman T ∧ ∀ k, Agrees D (sector T) k := by
  constructor
  · intro h
    exact ⟨h.model,h.wightman h.energy,h.agrees⟩
  · rintro ⟨T,W,ha⟩
    exact numbers_of_sector W ha

end ChargeLimit.Ordered
