import SelectedSector.CurrentSmear

/-! An explicit positive time and seam margin at every sharpening index. These are actual Schwartz tests of the original lattice. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff

variable {P : CurrentProfile} {u : ℝ} (T : CurrentTest P)

theorem CurrentTest.box (hu : 0 < u) (k : ℕ) (j : Fin 4)
    (x : E4) (hx : x ∈ Function.support (T.slice u k j)) :
    ∀ μ, |x μ| ≤ u^5+5*(u^4)⁻¹ := by
  obtain ⟨l,r,h⟩ := T.located hu k j hx
  intro μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · change |x 0| ≤ _
    rw [abs_of_nonneg ((by positivity : 0 ≤ (u^4)⁻¹/2).trans l)]
    exact r.trans (le_add_of_nonneg_left (by positivity))
  · exact (spatialPart_le x i).trans (h.trans (le_add_of_nonneg_right (by positivity)))

def CurrentTest.mark (hu : 0 < u) (k : ℕ) (j : Fin 4) : Test :=
  (compact_slab (T.box hu k j)).toSchwartzMap (T.smooth u k j)

theorem CurrentTest.support (hu : 0 < u) (k : ℕ) (j : Fin 4)
    {x : E4} (hx : x ∈ tsupport (T.mark hu k j)) :
    (u^4)⁻¹/2 ≤ x 0 ∧ ∀ μ, |x μ| ≤ u^5+5*(u^4)⁻¹ := by
  change x ∈ closure (Function.support (T.slice u k j)) at hx
  constructor
  · refine closure_minimal (t:={y : E4 | (u^4)⁻¹/2 ≤ y 0})
      (fun y hy => (T.located hu k j hy).1) (isClosed_le continuous_const ?_) hx
    exact (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).continuous
  · intro μ
    refine closure_minimal (t:={y : E4 | |y μ| ≤ u^5+5*(u^4)⁻¹})
      (fun y hy => T.box hu k j y hy μ) (isClosed_le ?_ continuous_const) hx
    exact (EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).continuous.abs

#print axioms XuGap.SelectedSector.CurrentTest.box
#print axioms XuGap.SelectedSector.CurrentTest.mark
#print axioms XuGap.SelectedSector.CurrentTest.support
end XuGap.SelectedSector
