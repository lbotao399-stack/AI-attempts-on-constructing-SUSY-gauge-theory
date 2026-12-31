import TargetProductPeriods.RowEquivalence
import TargetProductPeriods.CutoffCompactness

/-! The same cutoff subsequence works across periods, field labels, arities and supports. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def depths {α : Type} (φ : ℕ → ℕ) (x : ℕ → ℕ → α) : ℕ → ℕ → α :=
  thin (fun _ => φ) x

theorem ProductEstimates.compact (H : ProductEstimates c N a β Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) := by
  obtain ⟨φ,hφ,hc⟩ := common_capture atlas c N a β Z
  exact ⟨φ,hφ,hc.cutoff hφ (product_order_iff.mp H)⟩

theorem ProductClose.depths (h : ProductClose G j c N a β Z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ProductClose G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) :=
  fun k l u hu => (h k l u hu).refine (φ := fun _ => φ) (fun _ => hφ)

theorem shared_limit {o : Ops V} (E : Euclidean o G) (p : Path c N a β Z)
    (H : ProductEstimates c N a β Z) (h : ProductClose G j c N a β Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LatticeLimit G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) := by
  obtain ⟨φ,hφ,hc⟩ := H.compact
  exact ⟨φ,hφ,lattice_of_products E (p.thin (φ := fun _ => φ) (fun _ => hφ))
    (H.thin (φ := fun _ => φ) (fun _ => hφ)) (hc.limits (h.depths hφ))⟩

end
end TargetReconstruction.UniformOrder
