import D4Bridge.RosterGap
import XuGap.NeutralOrbit
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology

/-! Support reduction for a probability measure on a compact family of linear maps. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def orbitHull (f : G → D) (n : ℕ) : Set D :=
  Set.range fun z : ↥(stdSimplex ℝ (Fin n)) × (Fin n → G) => ∑ i, z.1.val i • f (z.2 i)

theorem hull_cover [FiniteDimensional ℝ D] (f : G → D) {x : D}
    (hx : x ∈ convexHull ℝ (Set.range f)) :
    ∃ n ≤ Module.finrank ℝ D + 1, x ∈ orbitHull f n := by
  obtain ⟨ι,fi,z,w,hs,hi,hw,he,hz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI := fi
  have ne : Nonempty ι := by
    by_contra h
    letI : IsEmpty ι := not_nonempty_iff.mp h
    exact zero_ne_one ((Finset.sum_of_isEmpty (f := w) (s := Finset.univ)).symm.trans he)
  letI := ne
  have hn : Fintype.card ι ≤ Module.finrank ℝ D + 1 := by
    rw [← hi.finrank_vectorSpan_add_one]
    exact Nat.add_le_add_right (Submodule.finrank_le _) 1
  choose v hv using (fun i => (show ∃ g, f g = z i from hs (Set.mem_range_self i)))
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,hn,(⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans he⟩, fun i => v (e i)),?_⟩
  change (∑ i, w (e i) • f (v (e i))) = x
  simp_rw [hv]
  exact (e.sum_comp (fun i => w i • z i)).trans hz

theorem hull_inside (f : G → D) (n : ℕ) : orbitHull f n ⊆ convexHull ℝ (Set.range f) := by
  rintro _ ⟨⟨w,g⟩,rfl⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => w.property.1 i)
    w.property.2 (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self (g i)))

#print axioms XuGap.NativeSchwartz.orbitHull
#print axioms XuGap.NativeSchwartz.hull_cover
#print axioms XuGap.NativeSchwartz.hull_inside
end XuGap.NativeSchwartz
