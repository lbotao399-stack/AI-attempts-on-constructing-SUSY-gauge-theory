import TargetUniformOrder.Readings
import TargetUniformOrder.Subsequence

/-! Recover both successive limits after one common cutoff refinement. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {Q : Atlas} {φ : ℕ → ℕ → ℕ}

def picked (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (φ : ℕ → ℕ → ℕ)
    (m k : ℕ) (l : Fin k → Paper.Field) (f : TestSpace (Sites k)) : ℂ :=
  limUnder atTop (fun n => latticeForm c N a β Z l m (φ m n) f)

theorem CountableReads.limits (h : CountableReads Q G j c N a β Z)
    (hφ : ∀ m, StrictMono (φ m)) (hc : Captures Q c N a β Z φ)
    {o : Ops V} (E : Euclidean o G) :
    Converges G j c (thin φ N) (thin φ a) (thin φ β) (thin φ Z) := by
  have hi (k : ℕ) (l : Fin k → Paper.Field) (f : TestSpace (Sites k)) (hf : TimeOrdered f) :
      ∀ᶠ m in atTop, Tendsto (fun n => latticeForm c N a β Z l m (φ m n) f)
        atTop (𝓝 (picked c N a β Z φ m k l f)) := by
    obtain ⟨r,hr⟩ := Q.covers k (tsupport f) hf.1 hf.2
    filter_upwards [hc.inner hφ l r (h.bound l r)] with m hm
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hm f hr))
  refine ⟨picked c N a β Z φ,fun k l f hf => hi k l f hf,fun k l f hf => ?_⟩
  exact ((h.all E l f hf).refine hφ).outer (S := fun m => picked c N a β Z φ m k l f)
    (hi k l f hf)

theorem CountableReads.periods (h : CountableReads Q G j c N a β Z)
    (hφ : ∀ m, StrictMono (φ m)) :
    PeriodBounds c (thin φ N) (thin φ a) (thin φ β) (thin φ Z) := by
  intro k l K hK hO
  obtain ⟨r,hr⟩ := Q.covers k K hK hO
  exact (sub_bound hφ ((h.bound l r).restrict hr)).common

theorem selected (P : Path c N a β Z) (h : CountableReads Q G j c N a β Z)
    {o : Ops V} (E : Euclidean o G) :
    ∃ φ : ℕ → ℕ → ℕ, (∀ m, StrictMono (φ m)) ∧
      LatticeLimit G j c (thin φ N) (thin φ a) (thin φ β) (thin φ Z) := by
  obtain ⟨u,hu,hc⟩ := capture Q c N a β Z
  have p := P.thin hu
  exact ⟨u,hu,assemble ⟨p.cutoff,p.positive,p.spacing,p.coupling,p.period,p.blocks,
    h.limits hu hc E⟩ (h.periods hu)⟩

end
end TargetReconstruction.UniformOrder
