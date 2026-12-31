import TargetProductReadings.JointLimit

/-! An exact product criterion for existence, and the original reconstruction theorem. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

theorem product_iff {o : Ops V} (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    ∃ R : ℕ → Regulator, Admissible c R ∧ ProductTests G j c R := by
  constructor
  · intro h
    obtain ⟨hc,B,hB⟩ := (finite_iff atlas E).mp h
    choose R hR using hB
    exact ⟨R,stage_products E hR hc⟩
  · rintro ⟨R,hR,p⟩
    exact ⟨_,_,_,_,p.limit E hR⟩

theorem product_root {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (hp : Admissible c R) (p : ProductTests G j c R)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,_,_,_,_,span,p.limit E hp,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
