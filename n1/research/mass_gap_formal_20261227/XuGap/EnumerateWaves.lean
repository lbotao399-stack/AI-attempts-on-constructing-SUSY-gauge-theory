import XuGap.FiniteWaves

/-!
# Finite phase sums indexed by changing finite types

At each resolution, enumerate all ordered pairs of cells. The
enumerations need not be compatible at different resolutions.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {Y κ : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Zero κ]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (p : ∀ n, ι n → κ) (u : ∀ n, ι n → Y)

def enumerateWaves : FiniteWaves κ Y where
  size n := Fintype.card (ι n)
  freq n j := if h : j < Fintype.card (ι n) then
    p n ((Fintype.equivFin (ι n)).symm ⟨j,h⟩) else 0
  coeff n j := if h : j < Fintype.card (ι n) then
    u n ((Fintype.equivFin (ι n)).symm ⟨j,h⟩) else 0

theorem enumerateWaves_eval (n : ℕ) (f : κ → ℂ) :
    (enumerateWaves p u).eval n f = ∑ i : ι n, f (p n i) • u n i := by
  unfold FiniteWaves.eval
  rw [Finset.sum_range]
  refine Eq.trans ?_ ((Fintype.equivFin (ι n)).symm.sum_comp
    (fun i : ι n => f (p n i) • u n i))
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < Fintype.card (ι n) := i.isLt
  simp only [enumerateWaves,dif_pos hi]
  rfl

omit [NormedSpace ℂ Y] in
theorem enumerateWaves_mem (s : Set κ) (hz : 0 ∈ s) (h : ∀ n i, p n i ∈ s) (n j : ℕ) :
    (enumerateWaves p u).freq n j ∈ s := by
  simp only [enumerateWaves]
  split
  · exact h _ _
  · exact hz

#print axioms XuGap.enumerateWaves_eval
#print axioms XuGap.enumerateWaves_mem

end XuGap
