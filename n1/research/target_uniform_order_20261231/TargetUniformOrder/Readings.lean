import TargetUniformOrder.Table
import TargetUniformOrder.SuccessiveError
import TargetUniformOrder.LocalIntegral

/-! Only countably many scalar readings, with no assumed fixed-period limit. -/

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

def CountableReads (Q : Atlas) (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) r,
    ProbeBounds (latticeForm c N a β Z l) (Q.test k r) ∧
    ∀ i, Close (latticeForm c N a β Z l) (Q.test k r i) (target G j l (Q.test k r i))

theorem CountableReads.bound (h : CountableReads Q G j c N a β Z)
    (l : Fin k → Paper.Field) (r : ℕ) :
    UniformBound (latticeForm c N a β Z l) (Q.K k r) :=
  (h k l r).1.uniform (Q.compact k r) (Q.family k r) sample_order

theorem CountableReads.all (h : CountableReads Q G j c N a β Z)
    {o : Ops V} (E : Euclidean o G) (l : Fin k → Paper.Field)
    (f : TestSpace (Sites k)) (hf : TimeOrdered f) :
    Close (latticeForm c N a β Z l) f (target G j l f) := by
  obtain ⟨r,hr⟩ := Q.covers k (tsupport f) hf.1 hf.2
  obtain ⟨C,hC,hz⟩ := target_bound (j := j) E (Q.compact k r) (Q.ordered k r) l
  exact fill_outer (Q.compact k r).isClosed (Q.family k r) (h.bound l r) hC hz (h k l r).2 f hr

set_option maxHeartbeats 1000000 in
theorem read_original (L : LatticeLimit G j c N a β Z) (Q : Atlas) :
    CountableReads Q G j c N a β Z := by
  intro k l r
  have hb : UniformBound (latticeForm c N a β Z l) (Q.K k r) :=
    L.bounded k l _ (Q.compact k r) (Q.ordered k r)
  refine ⟨hb.probes (Q.family k r),fun i => ?_⟩
  obtain ⟨S,hi,ho⟩ := L.converges
  exact Close.of_limits (S := fun m => S m k l (Q.test k r i))
    (hi k l _ (Q.time k r i)) (ho k l _ (Q.time k r i))

end
end TargetReconstruction.UniformOrder
