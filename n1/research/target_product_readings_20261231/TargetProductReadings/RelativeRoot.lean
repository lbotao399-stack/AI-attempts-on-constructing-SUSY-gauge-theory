import TargetProductReadings.RelativeError

/-! An equivalent existence criterion and conditional reconstruction using only nonempty even words. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

theorem relative_iff (E : Euclidean o G) (H : TargetLabels o o' j) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    ∃ R : ℕ → Regulator, Admissible c R ∧ RelativeReads 1 G j c R := by
  rw [even_iff E H]
  exact exists_congr fun _ => and_congr_right fun hp => even_iff_relative hp.cutoff _

theorem relative_limit (hp : Admissible c R) (E : Euclidean o G)
    (H : TargetLabels o o' j) (h : RelativeReads 1 G j c R) :
    LatticeLimit G j c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) := by
  have p := (even_iff_relative hp.cutoff 1).mpr h
  have h0 := (physical_iff_even hp.cutoff E H).mpr p
  exact ((product_iff_physical hp).mpr h0).limit E hp

theorem relative_root
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (hp : Admissible c R) (p : RelativeReads 1 G j c R)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,_,_,_,_,span,relative_limit hp E H p,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
