import ReadingFit.Sweep

/-! The cutoff is local to the requested block, so infinitely many profile orders can share a single inverse. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  {w : ι → ℕ} {A : Module.End ℂ (∀ i, E i)}

def solve (w : ι → ℕ) (A : Module.End ℂ (∀ i, E i)) : Module.End ℂ (∀ i, E i) :=
  LinearMap.pi (fun i => (LinearMap.proj i).comp (sweep A (w i+1)))

theorem Unitri.truncate (h : Unitri w A) (x : ∀ i, E i) (n : ℕ) :
    Before w n (solve w A x - sweep A n x) := by
  intro i hi
  rw [Pi.sub_apply]
  exact sub_eq_zero.mpr (h.stationary x hi (Nat.lt_succ_self (w i))).symm

theorem Unitri.solved (h : Unitri w A) (x : ∀ i, E i) :
    A (solve w A x) = x := by
  funext i
  have m := h.maps (h.truncate x (w i+1)) i (Nat.lt_succ_self _)
  have e := h.residual x (w i+1) i (Nat.lt_succ_self _)
  rw [map_sub,Pi.sub_apply] at m
  exact (sub_eq_zero.mp m).trans (sub_eq_zero.mp e).symm

theorem Unitri.back (h : Unitri w A) (x : ∀ i, E i) :
    solve w A (A x) = x := h.inj (h.solved _)

theorem Unitri.inverse (h : Unitri w A) : Unitri w (solve w A) := by
  intro x i b
  have c : Before w (w i) (solve w A x) := h.reflects (by rwa [h.solved])
  exact (h _ i c).symm.trans (congrFun (h.solved x) i)

def Unitri.iso (h : Unitri w A) : (∀ i, E i) ≃ₗ[ℂ] (∀ i, E i) :=
  { A with
    invFun := solve w A
    left_inv := h.back
    right_inv := h.solved }

end ReadingFit

#print axioms ReadingFit.Unitri.truncate
#print axioms ReadingFit.Unitri.solved
#print axioms ReadingFit.Unitri.back
#print axioms ReadingFit.Unitri.inverse
