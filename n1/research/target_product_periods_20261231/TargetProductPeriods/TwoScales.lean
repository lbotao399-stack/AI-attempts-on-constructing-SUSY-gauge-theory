import TargetProductReadings.ProductRoot

/-! Test-dependent thresholds for the inner limit and a row estimate on each separated Cartesian product. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

def ProductTail (A : ArrayForm (Sites k)) (D : Box k) (s : Fin k → Orders)
    (m : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ u : Factors k, InBox u D →
    ‖A m n (Boundary.tensor u)‖ ≤ B * ∏ i, gauge (s i) (u i)

def ProductOrder (A : ArrayForm (Sites k)) (D : Box k) : Prop :=
  ∃ s : Fin k → Orders, ∀ᶠ m in atTop, ProductTail A D s m

def ReadsTo (A : ArrayForm (Sites k)) (u : Factors k) (z : ℂ) : Prop :=
  ∃ T : ℕ → ℂ, (∀ᶠ m in atTop, Tendsto (fun n => A m n (Boundary.tensor u)) atTop (𝓝 (T m))) ∧
    Tendsto T atTop (𝓝 z)

def Disk (x : ℕ → ℂ) (b : ℝ) : Prop :=
  ∃ z : ℂ, Tendsto x atTop (𝓝 z) ∧ ‖z‖ ≤ b

def rowSamples (A : ArrayForm (Sites k)) (m : ℕ) (u : Factors k) :=
  fun n => A m n (Boundary.tensor u)

theorem ReadsTo.tail {u : Factors k} {z : ℂ} (h : ReadsTo A u z) :
    ∃ N : ℕ, ∀ m ≥ N, Disk (rowSamples A m u) N := by
  obtain ⟨T,hT,hz⟩ := h
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto _ hz).exists_norm_le
  obtain ⟨M,hM⟩ := eventually_atTop.mp hT
  refine ⟨max M ⌈B⌉₊,fun m hm => ⟨T m,hM m ((le_max_left _ _).trans hm),?_⟩⟩
  exact (hB _ ⟨m,rfl⟩).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

end
end TargetReconstruction.UniformOrder
