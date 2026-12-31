import TargetUniformOrder.Density
import TargetUniformOrder.Result

/-! Use one compact ordered window in every lattice and continuum reading. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

def WindowReads (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∃ (b : TestSpace (Sites k)) (T : ℕ → Frequency k → ℂ) (p q : ℕ) (C : ℝ),
      TimeOrdered b ∧ (∀ y ∈ K, b y = 1) ∧
      (∀ᵐ ξ, Tendsto (fun m => T m ξ) atTop (𝓝 (continuum (fun y => b y * density G j l y) ξ))) ∧
      (∀ᶠ m in atTop, ∀ᵐ ξ, ‖T m ξ‖ ≤ C * weight q ξ) ∧
      ∀ᶠ m in atTop,
        (∀ᵐ ξ, Tendsto (fun n => response c N a β Z l m n b ξ) atTop (𝓝 (T m ξ))) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
          ∀ ξ, ‖response c N a β Z l m n b ξ‖ ≤ B * weight p ξ

theorem WindowReads.scalar {o : Ops V} (h : WindowReads G j c N a β Z)
    (E : Euclidean o G) : Scalar G j c N a β Z := by
  intro k l K hK hO
  obtain ⟨b,T,p,q,C,hb,hb',ht,hq,he⟩ := h k l K hK hO
  refine ⟨fun _ _ => b,T,fun y => b y * density G j l y,p,q,C,integrable_window E l b hb,
    fun y hy => by simp only [hb' y hy,one_mul],ht,hq,?_⟩
  filter_upwards [he] with m hm
  obtain ⟨h₁,B,hB,h₂⟩ := hm
  exact ⟨h₁,B,hB,h₂.mono fun _ hn => ⟨hb',hn⟩⟩

theorem window_limit {o : Ops V} (P : Path c N a β Z) (h : WindowReads G j c N a β Z)
    (E : Euclidean o G) : LatticeLimit G j c N a β Z :=
  scalar_limit P (h.scalar E)

theorem window_root {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (B : WindowReads G j c N a β Z)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  scalar_root span P (B.scalar E) E H laws flux h

end
end TargetReconstruction.UniformOrder
