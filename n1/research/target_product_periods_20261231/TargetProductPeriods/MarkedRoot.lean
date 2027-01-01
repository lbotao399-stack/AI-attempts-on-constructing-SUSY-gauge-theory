import TargetProductPeriods.MarkedLimit

/-! Keep the same refinement for every arity and the original downstream hypotheses. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {u : Factors k} {P : Path c N a β Z}

theorem marked_root {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (hs : CenteredRows N c)
    (h₀ : CenteredPoints G j) (B : MarkedOrders P) (p : MarkedErrors G j P)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills := by
  obtain ⟨φ,_,L⟩ := marked_limit P hs E H h₀ B p
  exact superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,depths φ N,depths φ a,depths φ β,depths φ Z,span,L,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
