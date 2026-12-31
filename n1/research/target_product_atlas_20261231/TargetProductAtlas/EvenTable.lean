import TargetProductAtlas.ProductTable

/-! Clear the denominator only for a countable set of even products with at least two slots. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {P : Path c N a β Z}

theorem MarkedTable.close (h : MarkedTable G j P) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    (l : Fin k → Paper.Field) (p : RegionCode k) (i : SlotTable k) :
    Close (latticeForm c N a β Z l) (Boundary.tensor (sample p i))
      (target G j l (Boundary.tensor (sample p i))) := by
  have hu := sample_cuts p i
  by_cases hw : wordSign l = 1
  · rcases k with _ | (_ | k)
    · rw [empty_target E]
      exact error_of_exact P hu _ (Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        empty_word _ P.cutoff _ _)
    · rw [scalar_center E h₀ l hw]
      exact error_of_exact P hu _ (hs.mono fun _ hm => hm.mono fun _ hn =>
        physical_single _ P.cutoff hn _ _)
    exact (raw_error_iff P hu).mp (h _ (by omega) l hw p i)
  rw [odd_target E H hw hu.time]
  exact error_of_exact P hu _ (Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    odd_physical _ c l hw _)

theorem MarkedTable.along (h : MarkedTable G j P) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (B : BoundedProducts c (depths φ N) (depths φ a) (depths φ β) (depths φ Z)) :
    TableLimit G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) := by
  intro k l p i
  have he := (h.close hs E H h₀ l p i).refine (φ := fun _ => φ) (fun _ => hφ)
  exact he.outer (rows_converge (B k l _ p.property) (sample_in p i))

end
end TargetReconstruction.UniformOrder
