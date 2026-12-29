import EnergyFaithful
import EnergyOffGround
import EnergyVacuum
import TheoryCanonical

/-!
# The exact class of common null sets above and below the edge
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward GoT.Physical
variable {T : Theory}

theorem vacuum_detects (h : SYM T) (M : Model T) {s : Set ℝ}
    (z : ∀ x, marginal M.toBase x s = 0) : 0 ∉ s := by
  intro a
  have n := measure_mono_null (singleton_subset_iff.mpr a) (z (T.Ω : T.H))
  rw [ground, inner_self_eq_norm_sq_to_K, h.vacuum_norm] at n
  simp at n

theorem classification (h : SYM T) (M : Model T) {s : Set ℝ} (hs : MeasurableSet s) :
    (∀ x, marginal M.toBase x s = 0) ↔ 0 ∉ s ∧ volume (s ∩ Ioi (threshold T)) = 0 := by
  rw [threshold_eq h M]
  obtain ⟨gi,gl,gs⟩ := WardProof.GroupFacts
  have law (x) : marginal M.toBase x s = M.J.μ x (Prod.fst ⁻¹' s) :=
    Measure.map_apply measurable_fst hs
  constructor
  · intro p
    refine ⟨vacuum_detects h M p, faithful_above M.Z.action hs ?_ (edge_pos h M)
      (fun d hd => nonflat_above h M hd)⟩
    exact fun x => (law x).symm.trans (p x)
  · rintro ⟨zero,rest⟩ x
    exact (law x).trans (off_ground M.Z.action hs (edge_pos h M) (probe h M).2.1 zero rest x)

#print axioms GoT.Energy.vacuum_detects
#print axioms GoT.Energy.classification
end GoT.Energy
