import ChargeLimit.WardOneSided
import ChargeLimit.WardModels

/-! Apply the test directly to a bounded aggregate limit.
The sector law needed in the proof is supplied by disintegration.
No assumption on a common Hilbert space or the number of vacua. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}
open GNS
variable {M : S → Data} {B : TestFamily} {v : Physical.Word}

theorem aggregate_law (h : BoundedLimit L) :
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (R : S → QuantumTheory),
      Averages P R L.table 2 ∧ (∀ᵐ s ∂P, IsWightman (R s)) ∧
      WordMean P (fun s => (sector (R s)).moment) L.table.moment := by
  obtain ⟨S,_,P,D,g,hb,hs,_⟩ := h.law
  obtain ⟨R,hl,hr,hw⟩ := g.representatives IsWightman hb
    (hs.mono fun _ t => ⟨t.model,t.wightman t.energy,t.agrees⟩)
  have he : ∀ᵐ s ∂P, WightmanData (sector (R s)) :=
    Eventually.of_forall fun s => numbers_of_sector (hw s) (fun _ _ _ _ => rfl)
  refine ⟨S,inferInstance,P,R,?_,Eventually.of_forall hw,(hl.bounded_mean he hr).2⟩
  intro l q hq
  obtain ⟨hi,ht⟩ := hl.limits l q hq
  exact ⟨hi,tendsto_nhds_unique (h.converges.limit l q hq) ht⟩

def divWord (z y : ℂ) (α : Fin 4) (f : Test) (v : Physical.Word) :=
  Ward.equation z y 0 0 f (.div α) (ket v)

lemma divWord_iff (W : IsWightman T) (z y : ℂ) (α : Fin 4) (f : Test)
    (v : Physical.Word) :
    GNS.square (sector T).moment (divWord z y α f v) = 0 ↔
      divCurrent T z y α f (Physical.vec (kin W) v) = 0 := by
  rw [show (sector T).moment = vacuumNumber (kin W) from funext (sector_moment W)]
  exact Ward.square_zero (z:=z) (y:=y) (w:=0) (Physical.base W) 0 f (.div α) v

lemma divWord_mean (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (hm : WordMean P (fun s => (sector (R s)).moment) D.moment)
    (z y : ℂ) (α : Fin 4) (f : Test) (v : Physical.Word) :
    GNS.square D.moment (divWord z y α f v) = 0 ↔
      ∀ᵐ s ∂P, GNS.square (sector (R s)).moment (divWord z y α f v) = 0 := by
  apply hm.square_zero
  filter_upwards [hw] with s W
  have h := moment_axioms (numbers_of_sector (D:=sector (R s)) W (fun _ _ _ _ => rfl))
  exact ⟨h.fields,h.invariant⟩

end ChargeLimit.LatticeWard
