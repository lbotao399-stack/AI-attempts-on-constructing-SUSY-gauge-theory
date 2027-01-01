import TargetProductPeriods.PathCells

/-! On each compact product the covering read eventually agrees with every tensor reading at once. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {D : Box k} {u : Factors k} {P : Path c N a β Z}

theorem Path.box_images (P : Path c N a β Z) (h : Separated D) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ u : Factors k, InBox u D → ∀ l : Fin k → Paper.Field,
      physicalWord (P.cell m n) c l (fun i => u i) =
        latticeForm c N a β Z l m n (Boundary.tensor u) := by
  have e := eventually_all.mpr fun i => P.escape_box (h.compact i)
  filter_upwards [e] with m hm
  filter_upwards [eventually_all.mpr hm] with n hn
  intro u hu l
  let r := P.cell m n
  have he (i : Fin k) (x : Lattice r.size) :
      covered (lengthOf r) l (fun i => u i) i (position r.mesh x) =
        u i (position r.mesh x) :=
    hn i _ (hu i) (l i) x
  have he' : insertions (N := r.size) r.mesh r.Z l (covered (lengthOf r) l (fun i => u i)) =
      insertions (N := r.size) r.mesh r.Z l (fun i => u i) := by
    funext U
    simp only [insertions,smear,he]
  change physicalWord r _ _ _ = r.form c l (Boundary.tensor u)
  rw [physicalWord,he',tensor_expectation r P.cutoff]

end
end TargetReconstruction.UniformOrder
