import ReadingFit.Symbol

/-! The original Taylor sums on a slot. Every coefficient at the same degree is recovered in one step, for all four spin components together. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def slot (P : Symbol) : Module.End ℂ (Atom → ℂ) :=
  LinearMap.pi fun p => ∑ b ∈ Finset.Iic p.1, applyOrder P p b

theorem evaluate (P : Symbol) (p : Atom) (x : Atom → ℂ) :
    slot P x p = ∑ b ∈ Finset.Iic p.1, applyOrder P p b x := by
  simp [slot,LinearMap.sum_apply]

theorem AtOrigin.expansion {P : Symbol} (h : AtOrigin P) (p : Atom) (x : Atom → ℂ) :
    slot P x p = x p + ∑ b ∈ (Finset.Iic p.1).erase 0, applyOrder P p b x := by
  rw [evaluate, ← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr (show (0:Multi) ≤ p.1 from
    fun _ => Nat.zero_le _)),h.head]

theorem AtOrigin.tri {P : Symbol} (h : AtOrigin P) : Unitri degree (slot P) := by
  intro x p hp
  rw [h.expansion]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun b hb => ?_)
  obtain ⟨ne,le⟩ := Finset.mem_erase.mp hb
  rw [term]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hp _ (order_lt (Finset.mem_Iic.mp le) ne i),mul_zero]

theorem AtOrigin.solve_slot {P : Symbol} (h : AtOrigin P) (x : Atom → ℂ) :
    ∃! y, slot P y = x :=
  ⟨solve degree (slot P) x, h.tri.solved x,
    fun _ e => h.tri.inj (e.trans (h.tri.solved _).symm)⟩

end ReadingFit

#print axioms ReadingFit.evaluate
#print axioms ReadingFit.AtOrigin.expansion
#print axioms ReadingFit.AtOrigin.tri
#print axioms ReadingFit.AtOrigin.solve_slot
