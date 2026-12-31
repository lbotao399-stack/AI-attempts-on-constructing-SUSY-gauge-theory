import ChargeLimit.WardLift
import ChargeLimit.Minimal

/-! Test a compact insertion on the empty word. Vanishing of
its nonnegative mean is equivalent to a sectorwise operator law. -/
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
open Physical (Slot Word singleAt varied)
variable {w : ℂ} {s : Slot}

def EmptyRow (D : Data) (z y w : ℂ) (i : B.Insertion) :=
  GNS.square D.moment (residualWord z y w i.1 i.2.1 i.2.2 []) = 0

lemma empty_row (W : IsWightman T) (z y w : ℂ) (i : B.Insertion) :
    EmptyRow (B:=B) (sector T) z y w i ↔ Physical.Moment.operator i.1 i.2.1 z y w 1 i.2.2 T = 0 := by
  unfold EmptyRow
  rw [show (sector T).moment = vacuumNumber (kin W) from funext (sector_moment W)]
  have he := Ward.square_zero (z:=z) (y:=y) (w:=w) (Physical.base W)
    i.1 i.2.1 i.2.2 []
  refine he.trans ⟨?_,fun h => by rw [h,LinearMap.zero_apply]⟩
  exact (Physical.Moment.operator_form i.1
    (Physical.supported.compact (B.inside i.1 i.2.1.property)) z y w 1 i.2.2).separating W

lemma empty_mean (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (hm : WordMean P (fun s => (sector (R s)).moment) D.moment)
    (z y w : ℂ) (i : B.Insertion) :
    EmptyRow (B:=B) D z y w i ↔ ∀ᵐ s ∂P, Physical.Moment.operator i.1 i.2.1 z y w 1 i.2.2 (R s) = 0 := by
  have ht : ∀ᵐ j ∂P, LocalMoments (sector (R j)).moment := by
    filter_upwards [hw] with j W
    have h := moment_axioms (numbers_of_sector (D:=sector (R j)) W (fun _ _ _ _ => rfl))
    exact ⟨h.fields,h.invariant⟩
  exact (hm.square_zero ht _).trans
    (eventually_congr (hw.mono fun _ W => empty_row (B:=B) W z y w i))

theorem singles (W : IsWightman T) (hc : conserved T z y)
    (he : ∀ n (f : ↥(B.atRadius n)) b, Physical.Moment.operator n f z y w 1 (.single 0 b) T = 0)
    (n : ℕ) (f : ↥(B.atRadius n)) (a : Fin 2) (b : Bool) :
    Physical.Moment.operator n f z y w 1 (.single a b) T = 0 := by
  have hu (m : ℕ) (g : ↥(B.atRadius m)) (c : Bool) :
      singleAt T z y 0 m c g = varied T w 0 c g := sub_eq_zero.mp (he m g c)
  have hs := B.two_variations W hc hu
  apply B.detect_slot W n f (.single a b)
  intro v _
  exact sub_eq_zero.mpr (hs n a b f (B.inside n f.property)
    (B.decode v) (B.decode []) (B.compact v) (B.compact []))

end ChargeLimit.LatticeWard
