import TargetProductAtlas.Balls

/-! A countable family of separated rectangles contains every compact separated rectangle. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {D : Box k}

abbrev Code (k : ℕ) := ℕ × (Fin k → Finset ℕ)

def blocks (p : Code k) : Box k := fun i => region p.1 (p.2 i)

theorem cofinal (hD : Separated D) :
    ∃ p : Code k, Separated (blocks p) ∧ ∀ i, D i ⊆ blocks p i := by
  have hK : IsCompact (rectangle D) := isCompact_univ_pi hD.compact
  obtain ⟨δ,hd,hO⟩ := hK.exists_cthickening_subset_open (isOpen_ordered k) hD.ordered
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hd)
  choose t h1 h2 using fun i => approximate_region (hD.compact i) n hn
  refine ⟨(n,t),⟨fun i => compact_region _ _,?_⟩,h1⟩
  intro y hy
  choose z hz hz' using fun i => h2 i (y i) (hy i (mem_univ i))
  exact hO (Metric.thickening_subset_cthickening δ _
    (Metric.mem_thickening_iff.mpr ⟨z,fun i _ => hz i,(dist_pi_lt_iff hd).mpr hz'⟩))

abbrev RegionCode (k : ℕ) := {p : Code k // Separated (blocks p)}

theorem countable_regions (k : ℕ) : Countable (RegionCode k) := inferInstance

end
end TargetReconstruction.UniformOrder
