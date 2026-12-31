import ChargeLimit.WardAuxSignal
import ChargeLimit.WardCompared
import ChargeLimit.WardRecover

/-! This reduction needs the comparison of the auxiliary and external
currents only at order two, with exactly one external spectator. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest TestFamily conserved)
open Tubes
variable {L : Regulators} {M : Auxiliary L} {k : ℕ}
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}

def ComparePairs (L : Regulators) (M : Auxiliary L) (z y : ℂ) :=
  ∀ (α : Component) a, Compared L M (euclideanRows z y) α.val (Fin.last 1) (first a)

theorem ComparePairs.test (h : ComparePairs L M z y) (B : TestFamily) (hl : L.Scaling)
    (ht : ConvergesAt L D 2) (hj : ∀ n, Admissible (M n))
    (hm : Averages P R D 2) (hw : ∀ᵐ s ∂P, IsWightman (R s)) :
    AuxSmall B L hl.cutoff M z y ↔ ∀ᵐ s ∂P, conserved (R s) z y := by
  rw [← reflected_mean B hm hw]
  exact forall_congr' fun α => forall_congr' fun i =>
    recurrent_iff (aux_limit hl hj (fun a => (compared_iff ht).mp (h α a)) (window B i))
      (mean_nonneg hm hw z y α.val (window B i).early)

theorem ComparePairs.transfer (h : ComparePairs L M z y) (B : TestFamily)
    (hb : BoundedLimit L) (hj : ∀ n, Admissible (M n))
    (ha : Approaches A (euclideanRows z y)) :
    AuxSmall B L hb.converges.cutoff M z y ↔ Small B L hb.converges.cutoff A := by
  obtain ⟨S,_,P,R,hm,hw,_⟩ := aggregate_law hb
  have ht := at_order hb.converges 2
  exact (h.test B hb.converges.scaling ht hj hm hw).trans
    (test_iff B hb.converges.scaling ht ha hm hw).symm

theorem ComparePairs.all_orders (h : ComparePairs L M z y) (B : TestFamily)
    (hb : BoundedLimit L) (hj : ∀ n, Admissible (M n))
    (ha : Approaches A (euclideanRows z y)) :
    AuxSmall B L hb.converges.cutoff M z y ↔ Restored L hb.converges.cutoff A :=
  (h.transfer B hb hj ha).trans (recover B hb ha ha)

end ChargeLimit.LatticeWard
