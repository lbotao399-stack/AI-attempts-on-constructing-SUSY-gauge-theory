import SparseRunning.Letters

/-! Six ordered pairs span all contractions of two letters of weight three. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab

namespace SparseRunning

def bilin (i j : Fin 4) := two (basic i) (basic j)

theorem antisymm (i j : Fin 4) : bilin i j = -bilin j i := by
  unfold bilin two
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro c _
  obtain ⟨_,hi⟩ := basic_odd i c
  obtain ⟨_,hj⟩ := basic_odd j c
  rw [hi, hj, od_od]

theorem diagonal (i : Fin 4) : bilin i i = 0 := by
  have h : (2 : ℂ) • bilin i i = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (antisymm i i)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

def indices : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def six (k : Fin 6) := bilin (indices k).1 (indices k).2

theorem belongs (i j : Fin 4) : bilin i j ∈ Submodule.span ℂ (Set.range six) := by
  have ordered (u v : Fin 4) (h : u < v) : bilin u v ∈ Submodule.span ℂ (Set.range six) := by
    obtain ⟨k,hk⟩ := (show ∀ a b : Fin 4, a < b → ∃ k, indices k = (a,b) by decide) u v h
    exact Submodule.subset_span ⟨k,by simp only [six,hk]⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact ordered i j h
  · rw [diagonal]
    exact Submodule.zero_mem _
  · rw [antisymm]
    exact Submodule.neg_mem _ (ordered j i h)

end SparseRunning

#print axioms SparseRunning.antisymm
#print axioms SparseRunning.diagonal
#print axioms SparseRunning.belongs
