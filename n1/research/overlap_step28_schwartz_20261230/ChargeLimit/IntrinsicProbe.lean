import ChargeLimit.AnomalyLimit
import ChargeLimit.BornTarget

/-! A countable library of separated current readings. The reflected
test, direction, odd spectator and current component all come
from the index. No table or unknown charge enters this library. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}

/-- Component, window, reflected derivative, and three field indices. -/
abbrev Slot (B : TestFamily) :=
  Component × Address B × Fin 4 × Fin 4 × Fin 4 × Fin 4

theorem slots_countable (B : TestFamily) : Countable (Slot B) := by unfold Slot; infer_instance

def Slot.label (p : Slot B) : Paper.Field :=
  .strength p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

def Slot.pair (p : Slot B) : 𝓢(Points 2,ℂ) :=
  let a := window B p.2.1
  packetTest (twoSlots (across a.plane (partialTest a.test p.2.2.1)) a.test)

lemma Slot.ordered (p : Slot B) : TimeOrdered p.pair :=
  let a := window B p.2.1
  (before (a.early.diff p.2.2.1).across a.early).ordered2

def Slot.read (p : Slot B) (D : Data) (z y : ℂ) :=
  divergenceTest D (euclideanRows z y) p.1.val (LatticeWard.first p.label) p.pair

lemma Slot.linear (p : Slot B) (D : Data) (z y : ℂ) :
    p.read D z y = z * p.read D 1 0 + y * p.read D 0 1 := by
  simp only [read,divergenceTest,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Clover.split_euclidean z y]
  ring

lemma Slot.agrees (p : Slot B) (he : Agrees D E 2) (z y : ℂ) :
    p.read D z y = p.read E z y := by
  unfold read divergenceTest
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  rw [he _ _ (diff_supported p.ordered _)]

lemma Slot.vanish (p : Slot B) (hc : TwoPoint D z y) : p.read D z y = 0 :=
  hc _ p.1.property p.label _ p.ordered

end ChargeLimit.Intrinsic
