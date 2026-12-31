import ChargeLimit.WardLocal
import ChargeLimit.IntrinsicActive

/-! Selected vacuum rows after testing the divergence separately. Only the diagonal spin entries are needed in the two algebra clauses. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

def action : Physical.Slot → Prop
  | .div _ => False
  | s => Selected s

def Rows (B : TestFamily) (m : Word → ℂ) (z y w : ℂ) : Prop :=
  ∀ i : B.Insertion, action i.2.2 → Ward.error B m z y w i [] = 0

def Surface (B : TestFamily) (m : Word → ℂ) (z y w : ℂ) : Prop :=
  w ≠ 0 ∧ Ward.vacuumTest m z y = 0 ∧ Rows B m z y w

lemma selected_operator (W : IsWightman R) (hc : Surface B (sector R).moment z y w)
    (i : B.Insertion) (hs : action i.2.2) :
    Moment.operator i.1 i.2.1 z y w 1 i.2.2 R = 0 :=
  (empty_row (B:=B) W z y w i).mp (hc.2.2 i hs)

lemma full_operators (W : IsWightman R) (hd : conserved R z y)
    (hc : Surface B (sector R).moment z y w) :
    ∀ i : B.Insertion, Moment.operator i.1 i.2.1 z y w 1 i.2.2 R = 0 := by
  have ht := hc.2.1
  rw [show (sector R).moment = vacuumNumber (kin W) from funext (sector_moment W),
    Ward.vacuum_eval] at ht
  have ho (i : B.Insertion) (hs : Selected i.2.2) :
      Moment.operator i.1 i.2.1 z y w 1 i.2.2 R = 0 := by
    rcases i with ⟨n,f,s⟩
    cases s with
    | div a => exact hd a f _ (partial_eq f)
    | single a b =>
      exact selected_operator W hc ⟨n,f,.single a b⟩ hs
    | mixed a b l =>
      exact selected_operator W hc ⟨n,f,.mixed a b l⟩ hs
    | pure a b l =>
      exact selected_operator W hc ⟨n,f,.pure a b l⟩ hs
  have he : ∀ q, B.errorAt (kin W) q z y w 1 = 0 := by
    apply (B.short_equations W z y w 1 ht).mp
    intro q hq
    exact B.error_of_slot W q.1 q.2 (ho ⟨q.1.1,q.1.2.1,q.2⟩ hq.1)
  rintro ⟨n,f,s⟩
  exact B.detect_slot W n f s (fun b _ => he (⟨n,f,b,[]⟩,s))

lemma surface_of_tests (B : TestFamily) (h : Ward.Tests m z y w) : Surface B m z y w :=
  ⟨h.nonzero,h.vacuum,fun i _ => (h.counted B).equations i []⟩

theorem sector_test (W : IsWightman R) (B : TestFamily) :
    Ward.Tests (sector R).moment z y w ↔
      conserved R z y ∧ Surface B (sector R).moment z y w := by
  constructor
  · intro h
    refine ⟨?_,surface_of_tests B h⟩
    apply (on_vacuum B W z y).mp
    exact fun n f a => (h.counted B).equations ⟨n,f,.div a.val⟩ []
  rintro ⟨hd,h⟩
  have ha := moment_axioms (numbers_of_sector (D:=sector R) W (fun _ _ _ _ => rfl))
  apply (Ward.counted_iff B ⟨ha.fields,ha.invariant⟩).mp
  refine ⟨h.1,h.2.1,fun i b => ?_⟩
  exact lift_local W (supported.compact (B.inside i.1 i.2.1.property))
    (n:=i.1) (s:=i.2.2) (z:=z) (y:=y) (w:=w)
    ((empty_row (B:=B) W z y w i).mpr (full_operators W hd h i)) (B.decode b)

end ChargeLimit.Screen
