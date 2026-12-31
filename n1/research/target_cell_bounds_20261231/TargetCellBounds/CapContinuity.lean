import TargetCellBounds.CapData

/-! Take differences of the actual inner limits using all nonempty faces of a rectangle. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}


def capReading (A : ArrayForm (Sites k)) (m : ℕ) (u : Factors k) :=
  capLimit (rowSamples A m u)

def BoundedAt (A : ArrayForm (Sites k)) (D : Box k) (s : Fin k → Orders)
    (L : ℝ) (m : ℕ) : Prop :=
  ∀ u : Factors k, InBox u D → Disk (rowSamples A m u) (L * ∏ i, gauge (s i) (u i))

theorem cap_expansion {m : ℕ} {L : ℝ} (hd : UniformOrder.Separated D) (h : BoundedAt A D s L m)
    (u v : UniformOrder.Inputs D) :
    capReading A m (vals v) - capReading A m (vals u) =
      ∑ t ∈ nonemptyFaces k, ((-1:ℂ)^t.card) * capReading A m (face (vals u) (vals v) t) := by
  have hb (w : UniformOrder.Inputs D) : InBox (vals w) D := fun i => (w i).property
  have e (n : ℕ) : rowSamples A m (vals v) n - rowSamples A m (vals u) n =
      ∑ t ∈ nonemptyFaces k, ((-1:ℂ)^t.card) * rowSamples A m (face (vals u) (vals v) t) n := by
    rw [rowSamples,rowSamples,← map_sub,expansion,map_sum]
    simp only [map_smul,smul_eq_mul,rowSamples]
  apply tendsto_nhds_unique ((h _ (hb v)).cap.1.sub (h _ (hb u)).cap.1)
  simp only [e]
  exact tendsto_finsetSum _ fun t _ => ((h _ (face_inside hd u v t)).cap.1).const_mul _

theorem cap_change {m : ℕ} {L : ℝ} (hd : UniformOrder.Separated D) (h : BoundedAt A D s L m)
    (u v : UniformOrder.Inputs D) :
    dist (capReading A m (vals u)) (capReading A m (vals v)) ≤ changeBound L s u v := by
  rw [dist_comm,dist_eq_norm,cap_expansion hd h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (h _ (face_inside hd u v t)).cap.2

end
end TargetReconstruction.Cells
