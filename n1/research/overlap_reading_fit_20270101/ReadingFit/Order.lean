import ColumnTwist.Types

/-! A joint zero condition strictly below the indicated order. Blocks may have different dimensions, and there need be no bound on the list. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  {w : ι → ℕ} {A : Module.End ℂ (∀ i, E i)}

def Before (w : ι → ℕ) (n : ℕ) (x : ∀ i, E i) : Prop := ∀ i, w i < n → x i = 0

def Unitri (w : ι → ℕ) (A : Module.End ℂ (∀ i, E i)) : Prop :=
  ∀ x i, Before w (w i) x → A x i = x i

omit [∀ i, Module ℂ (E i)] in
theorem Before.restrict {x : ∀ i, E i} {m n : ℕ} (v : Before w n x) (h : m ≤ n) :
    Before w m x := fun i hi => v i (hi.trans_le h)

theorem Unitri.maps (h : Unitri w A) {n : ℕ} {x : ∀ i, E i} (b : Before w n x) :
    Before w n (A x) := by
  intro i hi
  exact (h x i (b.restrict hi.le)).trans (b i hi)

theorem Unitri.reflects (h : Unitri w A) {n : ℕ} {x : ∀ i, E i} (b : Before w n (A x)) :
    Before w n x := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have k := ih (b.restrict (Nat.le_succ n))
    intro i hi
    exact (h x i (k.restrict (Nat.le_of_lt_succ hi))).symm.trans (b i hi)

theorem Unitri.iff_before (h : Unitri w A) (x : ∀ i, E i) (n : ℕ) :
    Before w n (A x) ↔ Before w n x := ⟨h.reflects, h.maps⟩

theorem Unitri.inj (h : Unitri w A) : Injective A := by
  intro x y e
  have v : ∀ n, Before w n (x-y) := by
    intro n
    apply h.reflects
    rw [map_sub,e,sub_self]
    exact fun _ _ => rfl
  funext i
  exact sub_eq_zero.mp (v (w i + 1) i (Nat.lt_succ_self _))

end ReadingFit

#print axioms ReadingFit.Before.restrict
#print axioms ReadingFit.Unitri.maps
#print axioms ReadingFit.Unitri.reflects
#print axioms ReadingFit.Unitri.iff_before
#print axioms ReadingFit.Unitri.inj
