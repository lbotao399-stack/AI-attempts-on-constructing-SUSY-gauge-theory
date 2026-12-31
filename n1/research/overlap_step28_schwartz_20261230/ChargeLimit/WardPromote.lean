import ChargeLimit.WardLaw

/-! From only the vacuum to all word vectors. The converse uses
the empty vector, two spin indices, and countably many profiles. -/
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

def OnVacuum (B : TestFamily) (D : Data) (z y : ℂ) :=
  ∀ n (f : ↥(B.atRadius n)) (α : Component),
    GNS.square D.moment (divWord z y α.val f []) = 0

def OnWords (D : Data) (z y : ℂ) :=
  ∀ (α : Fin 4) (f : Test) (v : Physical.Word), GNS.square D.moment (divWord z y α f v) = 0

theorem on_vacuum (B : TestFamily) (W : IsWightman T) (z y : ℂ) :
    OnVacuum B (sector T) z y ↔ conserved T z y := by
  constructor
  · intro h
    have he (n : ℕ) (f : ↥(B.atRadius n)) (α : Component) :
        divCurrent T z y α.val f = 0 := by
      apply (Physical.Moment.div z y α.val (Physical.supported.compact
        (B.inside n f.property))).separating W
      exact (divWord_iff W z y α.val f []).mp (h n f α)
    exact extend W (B.two_divergences W (fun n f => he n f ⟨0,.inl rfl⟩)
      (fun n f => he n f ⟨2,.inr rfl⟩))
  intro h n f α
  rw [divWord_iff W,show divCurrent T z y α.val f = 0 from h _ _ _ (partial_eq f)]
  rfl

theorem vacuum_ae (B : TestFamily) (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (hm : WordMean P (fun s => (sector (R s)).moment) D.moment) (z y : ℂ) :
    OnVacuum B D z y ↔ ∀ᵐ s ∂P, conserved (R s) z y := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  refine Iff.trans (b:=∀ᵐ s ∂P, OnVacuum B (sector (R s)) z y) ?_
    (eventually_congr (hw.mono fun _ W => on_vacuum B W z y))
  unfold OnVacuum
  rw [ae_all_iff]
  refine forall_congr' fun n => ?_
  rw [ae_all_iff]
  refine forall_congr' fun f => ?_
  rw [ae_all_iff]
  exact forall_congr' fun α => divWord_mean hw hm z y α.val f []

theorem promote (B : TestFamily) (h : BoundedLimit L) (z y : ℂ) :
    OnVacuum B L.table z y ↔ OnWords L.table z y := by
  refine ⟨?_,fun hs _ f α => hs α.val f []⟩
  obtain ⟨S,_,P,R,_,hw,hm⟩ := aggregate_law h
  intro hs α f v
  apply (divWord_mean hw hm z y α f v).mpr
  filter_upwards [hw,(vacuum_ae B hw hm z y).mp hs] with s W hc
  rw [divWord_iff W,show divCurrent (R s) z y α f = 0 from hc _ _ _ (partial_eq f)]
  rfl

theorem word_test (B : TestFamily) (h : BoundedLimit L)
    (ha : Approaches A (euclideanRows z y)) :
    Small B L h.converges.cutoff A ↔ OnWords L.table z y := by
  obtain ⟨S,_,P,R,ht,hw,hm⟩ := aggregate_law h
  exact (test_iff B h.converges.scaling (at_order h.converges 2) ha ht hw).trans
    ((vacuum_ae B hw hm z y).symm.trans (promote B h z y))

end ChargeLimit.LatticeWard
