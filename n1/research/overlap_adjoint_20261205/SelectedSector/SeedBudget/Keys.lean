import SeedBudget.Likelihood

/-! The site and bond likelihood roster uses one key per coarse site and stored positive bond. Both endpoint tests survive periodic identification. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
variable {m : ℕ} [NeZero m]

def locations : Site m ⊕ Link m → Finset (ActualNativeFaceSelectorBall851.Site m)
  | .inl x => {anchor x}
  | .inr e => {anchor e.1,anchor (terminal e).1}

def address (x : ActualNativeFaceSelectorBall851.Site m) :
    Site m ⊕ Link m → Option (Bool × Fin 4)
  | .inl _ => none
  | .inr e => some (decide (x = anchor e.1),e.2)

theorem key_slots : slots Finset.univ (locations (m := m)) 9 := by
  rw [show 9 = Fintype.card (Option (Bool × Fin 4)) by simp]
  apply of_injection address
  intro x i _ hi j _ hj e
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [locations,Finset.mem_singleton] at hi hj
      exact congrArg Sum.inl (Guarded.anchor_injective (hi.symm.trans hj))
    | inr j => cases e
  | inr i =>
    cases j with
    | inl j => cases e
    | inr j =>
      simp only [address,Option.some.injEq,Prod.mk.injEq,decide_eq_decide] at e
      simp only [locations,Finset.mem_insert,Finset.mem_singleton] at hi hj
      apply congrArg Sum.inr
      by_cases h : x = anchor i.1
      · exact Prod.ext (Guarded.anchor_injective (h.symm.trans (e.1.mp h))) e.2
      apply terminal_injective
      exact Prod.ext (Guarded.anchor_injective
        ((hi.resolve_left h).symm.trans (hj.resolve_left (mt e.1.mpr h)))) e.2

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.locations
#print axioms XuGap.SeedBudget.address
#print axioms XuGap.SeedBudget.key_slots
