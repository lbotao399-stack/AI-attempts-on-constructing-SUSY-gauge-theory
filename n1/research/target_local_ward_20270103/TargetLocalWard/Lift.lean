import TargetLocalWard.Ward

/-! An actual cut in each periodic coordinate gives a common lift. It is enough to miss one terminal coordinate per direction. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
def Lifted (P : Set (Edge N)) : Prop :=
  ∃ ℓ : Lattice N → Fin 4 → ℝ, ∀ e ∈ P, ∀ i,
    ℓ (e.1 + unitStep e.2) i = ℓ e.1 i + if e.2 = i then 1 else 0

def misses (P : Set (Edge N)) (b : Lattice N) : Prop :=
  ∀ e ∈ P, (e.1 + unitStep e.2 : Lattice N) e.2 ≠ b e.2

theorem successor {n : ℕ} [NeZero n] (x y : ZMod n) (h : x + 1 ≠ y) :
    ((x + 1 - y).val : ℝ) = (x - y).val + (1:ℝ) := by
  rw [show x + 1 - y = x - y + 1 by abel]
  have lt := (x-y).val_lt
  have k : (x-y).val + 1 < n := by
    by_contra! hh
    have eq : (x-y).val + 1 = n := by omega
    have t := congrArg (fun a : ℕ => (a : ZMod n)) eq
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,ZMod.natCast_self] at t
    apply h
    exact sub_eq_zero.mp (by rw [show x + 1 - y = x - y + 1 by abel,t])
  rw [ZMod.val_add_of_lt]
  · have hn : 1 < n := by omega
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
    push_cast
    rfl
  · have hn : 1 < n := by omega
    rwa [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]

theorem lifted_of_misses {P : Set (Edge N)} {b : Lattice N} (h : misses P b) :
    Lifted P := by
  refine ⟨fun v i => ((v i - b i).val : ℝ),?_⟩
  intro e he i
  by_cases hi : e.2 = i
  · subst i
    have hne := h e he
    simp [unitStep] at hne ⊢
    simpa using successor _ _ hne
  · simp [unitStep,Ne.symm hi,hi]

end
end TargetLocalWard

#print axioms TargetLocalWard.Lifted
#print axioms TargetLocalWard.misses
#print axioms TargetLocalWard.successor
#print axioms TargetLocalWard.lifted_of_misses
