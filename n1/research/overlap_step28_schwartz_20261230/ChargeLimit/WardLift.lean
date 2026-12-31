import ChargeLimit.WardPromote

/-! Vacuum bounds and the disintegration built from the aggregate
allow the same vacuum reduction for all compact Ward residuals.
No choice of a word core in an individual sector is needed. -/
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
open Physical (Slot Word)

def residualWord (z y w : ℂ) (n : ℕ) (f : Test) (s : Slot) (v : Word) :=
  Ward.equation z y w n f s (ket v)

lemma lift_local (W : IsWightman T) {w : ℂ} {n : ℕ} (hf : HasCompactSupport (⇑f))
    {s : Slot} (h : GNS.square (sector T).moment (residualWord z y w n f s []) = 0)
    (v : Word) : GNS.square (sector T).moment (residualWord z y w n f s v) = 0 := by
  rw [show (sector T).moment = vacuumNumber (kin W) from funext (sector_moment W)] at h ⊢
  have he := (Ward.square_zero (z:=z) (y:=y) (w:=w) (Physical.base W) n f s []).mp h
  have hz := (Physical.Moment.operator_form n hf z y w 1 s).separating W he
  apply (Ward.square_zero (Physical.base W) n f s v).mpr
  rw [hz,LinearMap.zero_apply]

theorem lift_residual (h : BoundedLimit L) {w : ℂ} {n : ℕ}
    (hf : HasCompactSupport (⇑f)) {s : Slot}
    (he : GNS.square L.table.moment (residualWord z y w n f s []) = 0)
    (v : Word) : GNS.square L.table.moment (residualWord z y w n f s v) = 0 := by
  obtain ⟨S,_,P,R,_,hw,hm⟩ := aggregate_law h
  have ht : ∀ᵐ i ∂P, LocalMoments (sector (R i)).moment := by
    filter_upwards [hw] with i W
    have hh := moment_axioms (numbers_of_sector (D:=sector (R i)) W (fun _ _ _ _ => rfl))
    exact ⟨hh.fields,hh.invariant⟩
  apply (hm.square_zero ht _).mpr
  filter_upwards [hw,(hm.square_zero ht _).mp he] with i W hi
  exact lift_local W hf hi v

end ChargeLimit.LatticeWard
