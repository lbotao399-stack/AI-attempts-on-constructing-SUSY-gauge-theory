import ChargeLimit.WardScope
import ChargeLimit.WardNoCancellation

/-! Necessary and sufficient, from countably many unseparated
Euclidean two-point tests. The coefficients are common to all
tests, and to almost every sector. -/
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

lemma Silent.trial_zero {B : TestFamily} (h : Silent B (sector T) z y)
    (W : IsWightman T) (n : ℕ) (f : ↥(B.atRadius n)) (α : Fin 4)
    (hα : α = 0 ∨ α = 2) (ν : Fin 4) (a : Paper.Field) :
    let hf := Physical.supported.compact (B.inside n f.property)
    amplitude (sector T) z y α a (mirrored (partial_compact hf ν)) hf = 0 := by
  intro hf
  let u := trial (mirrored (partial_compact hf ν)) hf
  rw [amplitude,evaluated _ _ _ _ W,boundary _ _ _ _ W,mul_zero]
  intro m r
  rw [wick_current]
  exact vanish_at W a (splitProbe u m r) (h ⟨α,hα⟩ ⟨n,f,ν,m,r⟩)

theorem reflected (B : TestFamily) (W : IsWightman T) (z y : ℂ) :
    Silent B (sector T) z y ↔ conserved T z y := by
  constructor
  · intro h
    apply (character B W z y).mp
    intro n f α hα
    unfold square pairing
    refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun d _ => ?_
    simp only [h.trial_zero W n f α hα ν,mul_zero,Finset.sum_const_zero]
  intro h α i
  rw [readAt,score_zero W h _ (window B i).early,Complex.zero_re]

theorem reflected_mean (B : TestFamily) (ha : Averages P R D 2)
    (hw : ∀ᵐ s ∂P, IsWightman (R s)) (z y : ℂ) :
    Silent B D z y ↔ ∀ᵐ s ∂P, conserved (R s) z y := by
  have he : Silent B D z y ↔ ∀ᵐ s ∂P, Silent B (sector (R s)) z y := by
    unfold Silent
    rw [ae_all_iff]
    refine forall_congr' fun α => ?_
    rw [ae_all_iff]
    exact forall_congr' fun i => no_cancellation ha hw z y α.val (window B i).early
  exact he.trans (eventually_congr (hw.mono fun _ W => reflected B W z y))

end ChargeLimit.LatticeWard
