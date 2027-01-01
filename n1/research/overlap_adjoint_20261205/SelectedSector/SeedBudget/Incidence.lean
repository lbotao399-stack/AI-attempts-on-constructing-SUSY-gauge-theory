import SeedBudget.Absorption

/-! Local address counts for positive links and their two projected endpoints, including translated blocks. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 Guarded
open ActualFiniteSU2OverlapU01 (Link advance)
open ActualNativeSignedRootedPredictor851 (retreat retreat_advance)
variable {l m : ℕ} [NeZero l] [NeZero m]

theorem either_slot {Y I : Type} {s : Finset I} {a b d : I → Finset Y} {k j : ℕ}
    (h : slots s a k) (g : slots s b j) (u : ∀ i x, x ∈ d i → x ∈ a i ∨ x ∈ b i) :
    slots s d (k+j) := by
  classical
  intro x
  have inc : s.filter (fun i => x ∈ d i) ⊆
      s.filter (fun i => x ∈ a i) ∪ s.filter (fun i => x ∈ b i) := by
    intro i hi
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hi
    rcases u i x hx with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,ha⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,hb⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (h x) (g x)))

def terminal (e : Link m) : Link m := (advance e.1 e.2,e.2)

theorem terminal_injective : Function.Injective (terminal (m := m)) := by
  have a : Function.LeftInverse (fun e : Link m => (retreat e.1 e.2,e.2)) terminal :=
    fun i => Prod.ext (retreat_advance _ _) rfl
  exact a.injective

def projected (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (e : Link (l*m)) :=
  (location l m o e).1

def endpoints (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (e : Link (l*m)) : Finset (Site m) :=
  {projected l m o e,projected l m o (terminal e)}

theorem link_slots (o : Index) (s : Finset (Link (l*m))) {f : Link (l*m) → Link (l*m)}
    (hf : Function.Injective f) :
    slots s (fun i => {projected l m o (f i)}) (l^4 * 4) := by
  rw [← directions]
  apply of_injection (fun _ i => (location l m o (f i)).2)
  intro x i _ hi j _ hj e
  exact hf ((location l m o).injective
    (Prod.ext ((Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)) e))

theorem frozen_slots (o : Index) (s : Finset (Link (l*m))) :
    slots s (fun i => {projected l m o i}) (l^4 * 4) :=
  link_slots o s Function.injective_id

theorem paired_slots (o : Index) :
    slots Finset.univ (endpoints l m o) (l^4*4+l^4*4) := by
  apply either_slot (frozen_slots o _) (link_slots o _ terminal_injective)
  intro i x hx
  simpa only [endpoints,Finset.mem_insert,Finset.mem_singleton] using hx

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.either_slot
#print axioms XuGap.SeedBudget.terminal
#print axioms XuGap.SeedBudget.terminal_injective
#print axioms XuGap.SeedBudget.projected
#print axioms XuGap.SeedBudget.endpoints
#print axioms XuGap.SeedBudget.link_slots
#print axioms XuGap.SeedBudget.frozen_slots
#print axioms XuGap.SeedBudget.paired_slots
