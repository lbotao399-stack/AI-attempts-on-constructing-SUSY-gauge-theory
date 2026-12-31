import TargetUniformOrder.Backward
import TargetUniformOrder.CountableRoot

/-! Exact existence criterion by finite lists of simultaneous tests. All stages and uniform budgets remain required. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {Q : Atlas} {B : Window → Budget} {R : ℕ → Regulator}

theorem stage_limit {o : Ops V} (E : Euclidean o G)
    (h : ∀ n, Stage Q G j c B n (R n)) (hc : IsCutoff c) :
    LatticeLimit G j c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) := by
  have hp := stage_path h hc
  refine assemble ⟨hp.cutoff,hp.positive,hp.spacing,hp.coupling,hp.period,hp.blocks,?_⟩ ?_
  · exact ⟨fun _ _ l f => target G j l f,fun _ l f hf =>
      Eventually.of_forall fun _ => all_tests E h l f hf,fun _ _ _ _ => tendsto_const_nhds⟩
  · intro k l K hK hO
    obtain ⟨r,hr⟩ := Q.covers k K hK hO
    exact ((stage_bound h l r).restrict hr).common

theorem finite_iff (Q : Atlas) {o : Ops V} (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    IsCutoff c ∧ Feasible Q G j c := by
  constructor
  · rintro ⟨N,a,β,Z,L⟩
    exact ⟨L.cutoff,(read_original L Q).feasible
      ⟨L.cutoff,L.positive,L.spacing,L.coupling,L.period,L.blocks⟩⟩
  · rintro ⟨hc,B,h⟩
    choose R hR using h
    exact ⟨rows R Regulator.size,rows R Regulator.mesh,rows R Regulator.beta,rows R Regulator.Z,
      stage_limit E hR hc⟩

theorem finite_root {Q : Atlas} {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (hc : IsCutoff c) (hF : Feasible Q G j c)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills := by
  obtain ⟨N,a,β,Z,L⟩ := (finite_iff (j := j) Q E).mpr ⟨hc,hF⟩
  exact superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,N,a,β,Z,span,L,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
