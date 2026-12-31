import TargetUniformOrder.Application
import TargetUniformOrder.Successive

/-! Root with both successive limits and the uniform lattice bound obtained from scalar frequency readings. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

theorem scalar_root {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (B : Scalar G j c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,N,a,β,Z,span,scalar_limit P B,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
