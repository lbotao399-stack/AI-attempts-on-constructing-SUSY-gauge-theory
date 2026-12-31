import TargetProductReadings.Grid
import TargetProductReadings.TwoValues
import TargetProductReadings.RelativeRoot

/-! Exact supplier on centered sequences. Only even-parity products of length at least two remain. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

theorem centered_iff (hp : Admissible c R) (hs : CenteredPath c R)
    (E : Euclidean o G) (H : TargetLabels o o' j) :
    JointTests G j c R ↔ CenteredPoints G j ∧ RelativeReads 2 G j c R :=
  (joint_iff_even hp E H).trans ((centered_even hp.cutoff hs E).trans
    (and_congr_right fun _ => even_iff_relative hp.cutoff _))

theorem centered_limit (hp : Admissible c R) (hs : CenteredPath c R)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (h₀ : CenteredPoints G j) (h : RelativeReads 2 G j c R) :
    LatticeLimit G j c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) :=
  ((joint_iff_product E).mp ((centered_iff hp hs E H).mpr ⟨h₀,h⟩)).limit E hp

theorem centered_root
    {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (hp : Admissible c R) (hs : CenteredPath c R)
    (h₀ : CenteredPoints G j) (p : RelativeReads 2 G j c R)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  superYangMills_of_averageInputs
    ⟨V,o,o',j,d,δ,z,y,w,G,c,_,_,_,_,span,centered_limit hp hs E H h₀ p,E,H,laws,flux,h⟩

end
end TargetReconstruction.UniformOrder
