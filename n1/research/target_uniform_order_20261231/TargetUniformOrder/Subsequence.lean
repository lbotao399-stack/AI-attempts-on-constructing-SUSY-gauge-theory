import TargetUniformOrder.Table

/-! For any sufficiently large period, every test on one compact set has a limit on the common subsequence. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

variable {Q : Atlas} {φ : ℕ → ℕ → ℕ}

theorem Captures.inner (h : Captures Q c N a β Z φ) (hφ : ∀ m, StrictMono (φ m))
    (l : Fin k → Paper.Field) (r : ℕ)
    (hb : UniformBound (latticeForm c N a β Z l) (Q.K k r)) :
    ∀ᶠ m in atTop, ∀ f ∈ testsOn (Q.K k r), CauchySeq (fun n =>
      latticeForm c N a β Z l m (φ m n) f) := by
  obtain ⟨s,hs⟩ := hb.common
  filter_upwards [hs] with m hm
  obtain ⟨B,hB,hb⟩ := hm
  apply fill_inner (A := fun m n => latticeForm c N a β Z l m (φ m n))
    (s := s) (Q.compact k r).isClosed (Q.family k r)
  · exact ⟨B,hB,(hφ m).tendsto_atTop.eventually hb⟩
  · intro i
    exact h m k l r i ⟨B * gauge s (Q.test k r i),hb.mono fun _ hn => hn _ (Q.supports k r i)⟩

theorem sub_bound (hφ : ∀ m, StrictMono (φ m)) {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : ArrayForm X} {T : Set X}
    (h : UniformBound A T) : UniformBound (fun m n => A m (φ m n)) T := by
  obtain ⟨C,s,h⟩ := h
  exact ⟨C,s,along hφ h⟩

end
end TargetReconstruction.UniformOrder
