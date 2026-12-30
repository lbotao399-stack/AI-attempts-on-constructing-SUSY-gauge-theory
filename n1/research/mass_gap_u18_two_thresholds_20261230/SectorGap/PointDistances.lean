import SectorGap.PointTests

/-!
# The four distances used in the running test

The distance in the third row is r+s while its normalization is
at r. The comparison needs only that the distance dominates the
normalizing scale and that both tend to zero.
-/

noncomputable section
open scoped Topology
open Filter

namespace SectorGap.Point

def gap (r s : ℝ) (k : Fin 4) := finish r s k - start r k

theorem mesh_gap {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : Fin 4) :
    mesh r s k ≤ gap r s k := by
  fin_cases k <;> simp [gap,mesh,finish,start] <;> linarith

variable (w : Scales)

theorem Scales.coefficient_gap (i : Index) (q : ℕ) :
    ‖coefficient i (w.r q) (w.s q)‖ ≤ gap (w.r q) (w.s q) i.1 ^ 4 := by
  have m : 0 < mesh (w.r q) (w.s q) i.1 ∧ mesh (w.r q) (w.s q) i.1 < 1 := by
    rcases i with ⟨k,a,b⟩
    fin_cases k <;> simp [mesh,w.small_r q,w.small_s q]
  exact (weight_bound m.1 m.2 _ _).trans
    (pow_le_pow_left₀ m.1.le (mesh_gap (w.small_r q).1 (w.small_s q).1 _) _)

theorem Scales.gap_limit (k : Fin 4) :
    Tendsto (fun q => gap (w.r q) (w.s q) k) atTop (𝓝 0) := by
  have h : Tendsto (fun q => 2 * w.r q) atTop (𝓝 0) := by
    simpa only [mul_zero] using w.shrink.const_mul 2
  have p : Tendsto (fun q => w.r q + w.s q) atTop (𝓝 0) := by
    simpa only [add_zero] using w.shrink.add w.smaller
  fin_cases k
  · simpa [gap,finish,start] using h
  · simpa [gap,finish,start] using h.sub w.shrink
  · simpa [gap,finish,start] using p
  · simpa [gap,finish,start] using p.sub w.shrink

end SectorGap.Point

#print axioms SectorGap.Point.mesh_gap
#print axioms SectorGap.Point.Scales.coefficient_gap
#print axioms SectorGap.Point.Scales.gap_limit
