import ChargeLimit.IntrinsicProbe

/-! Two fixed three-point readings. Their coefficients do not
depend on the table, the current or a previous reading. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}

abbrev Channel (B : TestFamily) := Fin 2 × (Σ n : ℕ, ↥(B.atRadius n))

instance (B : TestFamily) : Countable (Channel B) := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  unfold Channel
  infer_instance

lemma Channel.inside (c : Channel B) : c.2.2.val ∈ supported c.2.1 :=
  B.inside _ c.2.2.property

def Channel.weight (c : Channel B) (D : Data) := weight2 D c.1 c.inside
def Channel.energy (c : Channel B) (D : Data) := energy2 D c.1 c.inside
def Channel.action (c : Channel B) (D : Data) (z y : ℂ) :=
  extract (action_length z y c.1 c.2.1 (supported.compact c.inside)) D

lemma action_linear (z y : ℂ) (α : Fin 2) (n : ℕ) (hf : HasCompactSupport (⇑f)) :
    actionWord z y α n hf = z • actionWord 1 0 α n hf + y • actionWord 0 1 α n hf := by
  unfold actionWord Born.pair
  rw [← mul_smul_comm,← mul_smul_comm,← mul_add]
  congr 1
  exact funext fun R => split_single R z y α n true f

lemma Channel.relation (c : Channel B) (h : Observed D M z y w) :
    z * c.action D 1 0 + y * c.action D 0 1 = w * c.weight D := by
  rw [action,action,weight,weight2,extract_eq _ h.third,extract_eq _ h.third,
    extract_eq _ h.second,← h.action c.1 c.inside,action_linear z y,map_add,map_smul,map_smul]
  rfl

lemma Channel.balance (c : Channel B) (h : Observed D M z y w) :
    c.energy D = (‖w‖:ℂ)^2 * c.weight D := by
  rw [energy,weight,energy2,weight2,extract_eq _ h.second,extract_eq _ h.second,h.energy]

end ChargeLimit.Intrinsic
