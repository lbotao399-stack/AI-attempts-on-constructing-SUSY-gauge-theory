import ChargeLimit.IntrinsicChannel

/-! Four order-two numbers and two order-three numbers at a single
index suffice for the linear system. An index can be qualified
using only order two. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}

abbrev Index (B : TestFamily) := Slot B × Channel B

theorem index_countable (B : TestFamily) : Countable (Index B) := by
  haveI := slots_countable B
  unfold Index
  infer_instance

structure Six where
  divS : ℂ
  divT : ℂ
  weight : ℂ
  energy : ℂ
  actS : ℂ
  actT : ℂ

def sample (D : Data) (i : Index B) : Six :=
  ⟨i.1.read D 1 0, i.1.read D 0 1, i.2.weight D, i.2.energy D,
    i.2.action D 1 0, i.2.action D 0 1⟩

def Six.good (a : Six) := a.divT ≠ 0 ∧ a.weight ≠ 0

structure System (a : Six) (z y w : ℂ) : Prop where
  divergence : z * a.divS + y * a.divT = 0
  energy : a.energy = (‖w‖:ℂ)^2 * a.weight
  action : z * a.actS + y * a.actT = w * a.weight
  nonzero : w ≠ 0

theorem system (h : ChargedLaw L z y w Interacting) (i : Index B) :
    System (sample L.table i) z y w := by
  obtain ⟨M,hm⟩ := observe h
  refine ⟨?_,i.2.balance hm,i.2.relation hm,law_nonzero h⟩
  exact (i.1.linear _ _ _).symm.trans (i.1.vanish hm.conserved)

theorem same_sample (he : Agrees D E 2) (hh : Agrees D E 3) (i : Index B) :
    sample D i = sample E i := by
  unfold sample Channel.weight Channel.energy weight2 energy2 Channel.action
  rw [i.1.agrees he,i.1.agrees he,same_reading (finite_reading _) he,
    same_reading (finite_reading _) he,same_reading (finite_reading _) hh,
    same_reading (finite_reading _) hh]

end ChargeLimit.Intrinsic
