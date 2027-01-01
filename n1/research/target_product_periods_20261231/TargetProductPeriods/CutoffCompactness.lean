import TargetProductPeriods.SharedDepth
import TargetProductPeriods.Residual

/-! At every sufficiently large fixed period, all tests on a compact ordered set converge along one common sequence. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {Q : Atlas} {φ : ℕ → ℕ}

def CutoffLimits (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∀ᶠ m in atTop, ∀ f ∈ testsOn K,
      ∃ z : ℂ, Tendsto (fun n => latticeForm c N a β Z l m n f) atTop (𝓝 z)

theorem Captures.cutoff (h : Captures Q c N a β Z (fun _ => φ)) (hφ : StrictMono φ)
    (B : PeriodBounds c N a β Z) :
    CutoffLimits c (thin (fun _ => φ) N) (thin (fun _ => φ) a)
      (thin (fun _ => φ) β) (thin (fun _ => φ) Z) := by
  intro k l K hK hO
  obtain ⟨r,hr⟩ := Q.covers k K hK hO
  filter_upwards [h.at_periods hφ l r (B k l _ (Q.compact k r) (Q.ordered k r))] with m hm
  intro f hf
  exact cauchySeq_tendsto_of_complete (hm f ((show tsupport f ⊆ K from hf).trans hr))

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V}

theorem CutoffLimits.limits (H : CutoffLimits c N a β Z) (P : ProductClose G j c N a β Z) :
    ProductLimits G j c N a β Z := by
  intro k l u hu
  let f := Boundary.tensor u
  let S (m : ℕ) := capLimit (fun n => latticeForm c N a β Z l m n f)
  have hi : ∀ᶠ m in atTop, Tendsto (fun n => latticeForm c N a β Z l m n f) atTop (𝓝 (S m)) := by
    filter_upwards [H k l (tsupport f) hu.time.1 hu.time.2] with m hm
    exact tendsto_nhds_limUnder (hm f (Subset.rfl))
  exact ⟨S,hi,(P k l u hu).outer hi⟩

end
end TargetReconstruction.UniformOrder
