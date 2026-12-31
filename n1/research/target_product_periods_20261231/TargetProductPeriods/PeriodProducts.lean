import TargetProductPeriods.ProductWindows
import TargetProductPeriods.PathFrom
import TargetProductPeriods.JointToProducts

/-! The original double limit on the original array is equivalent to a criterion on products alone. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem lattice_of_products {o : Ops V} (E : Euclidean o G)
    (p : Path c N a β Z) (H : ProductEstimates c N a β Z)
    (P : ProductLimits G j c N a β Z) : LatticeLimit G j c N a β Z :=
  window_limit p (product_windows E H P) E

theorem period_iff {o : Ops V} (E : Euclidean o G) :
    LatticeLimit G j c N a β Z ↔
      Path c N a β Z ∧ ProductEstimates c N a β Z ∧ ProductLimits G j c N a β Z :=
  ⟨fun L => ⟨path_of_lattice L,estimates_of_lattice L,limits_of_lattice L⟩,
    fun h => lattice_of_products E h.1 h.2.1 h.2.2⟩

theorem product_period_root {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (p : Path c N a β Z) (B : ProductEstimates c N a β Z) (P : ProductLimits G j c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  window_root span p (product_windows E B P) E H laws flux h

end
end TargetReconstruction.UniformOrder
