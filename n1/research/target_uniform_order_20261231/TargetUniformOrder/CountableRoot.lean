import TargetUniformOrder.Recovered
import TargetUniformOrder.ProbeCriterion
import TargetUniformOrder.Window

/-! For the same physical correlations, cutoff and labels, countable readings are an equivalent existence criterion. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

theorem countable_iff (Q : Atlas) {o : Ops V} (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), Path c N a β Z ∧
      CountableReads Q G j c N a β Z) := by
  constructor
  · rintro ⟨N,a,β,Z,L⟩
    exact ⟨N,a,β,Z,⟨L.cutoff,L.positive,L.spacing,L.coupling,L.period,L.blocks⟩,
      read_original L Q⟩
  · rintro ⟨N,a,β,Z,P,h⟩
    obtain ⟨u,_,L⟩ := selected P h E
    exact ⟨thin u N,thin u a,thin u β,thin u Z,L⟩

theorem countable_root {Q : Atlas} {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (B : CountableReads Q G j c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills := by
  obtain ⟨u,_,L⟩ := selected P B E
  exact superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,thin u N,thin u a,thin u β,thin u Z,span,L,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
