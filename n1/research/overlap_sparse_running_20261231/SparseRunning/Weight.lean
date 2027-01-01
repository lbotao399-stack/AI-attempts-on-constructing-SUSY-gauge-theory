import SparseRunning.Pairs

/-! The original low contraction theorem leaves no word of length three at weight six. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab

namespace SparseRunning

theorem spans_low : Low 6 ≤ Submodule.span ℂ (Set.range six) := by
  have aux : Submodule.span ℂ (Contr 6) ≤ Submodule.span ℂ (Set.range six) := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with ⟨s,t,hs,ht,w,rfl⟩|⟨s,t,r,hs,ht,hr,w,_⟩
    · have s0 := good_wt hs
      have t0 := good_wt ht
      obtain ⟨i,rfl⟩ := classify s hs (by omega)
      obtain ⟨j,rfl⟩ := classify t ht (by omega)
      exact belongs i j
    · have s0 := good_wt hs
      have t0 := good_wt ht
      have r0 := good_wt hr
      omega
  exact fun _ h => aux (low_contr (by decide) h)

theorem low_bound : Module.finrank ℂ (Low 6) ≤ 6 := by
  letI : Module.Finite ℂ (Submodule.span ℂ (Set.range six)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range six)
  exact (Submodule.finrank_mono spans_low).trans
    ((finrank_range_le_card six).trans (by simp))

end SparseRunning

#print axioms SparseRunning.spans_low
#print axioms SparseRunning.low_bound
