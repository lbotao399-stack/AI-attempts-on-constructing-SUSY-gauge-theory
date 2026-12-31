import ChargeLimit.WardFactor
import ChargeLimit.WardCauchy

/-! A countable list of reflected measurements. Each measurement
uses only the earlier half of an analytic probe, reflected across
a separating plane, together with the current coefficients. -/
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

structure Window where
  plane : ℝ
  test : Test
  early : Early plane test

def watch {q : 𝓢(Points 2,ℂ)} (s : Split q) : Window :=
  ⟨s.plane,s.earlier,s.early⟩

def readAt (D : Data) (z y : ℂ) (α : Fin 4) (w : Window) :=
  (score D z y α w.plane w.test).re

theorem vanish_at (W : IsWightman T) (a : Paper.Field) {q : 𝓢(Points 2,ℂ)}
    (s : Split q) (h : readAt (sector T) z y α (watch s) = 0) :
    divergenceTest (sector T) (euclideanRows z y) α (first a) q = 0 := by
  have he := kills W a s.late s.early (z:=z) (y:=y) (α:=α) h
  exact (congrArg (divergenceTest (sector T) (euclideanRows z y) α (first a))
    s.product_eq).trans ((divergence_mixed _ _ _ _ _ s.late.1 s.early.1).trans
      (by rw [he,mul_zero]))

abbrev Component := {i : Fin 4 // i = 0 ∨ i = 2}

abbrev Address (B : TestFamily) :=
  Σ n : ℕ, ↥(B.atRadius n) × Fin 4 × ℕ × ℕ

instance (B : TestFamily) : Countable (Address B) := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  unfold Address
  infer_instance

def window (B : TestFamily) (i : Address B) : Window :=
  let hf := Physical.supported.compact (B.inside i.1 i.2.1.property)
  let u := trial (mirrored (partial_compact hf i.2.2.1)) hf
  watch (splitProbe u i.2.2.2.1 i.2.2.2.2)

def Silent (B : TestFamily) (D : Data) (z y : ℂ) :=
  ∀ (α : Component) (i : Address B), readAt D z y α.val (window B i) = 0

end ChargeLimit.LatticeWard
