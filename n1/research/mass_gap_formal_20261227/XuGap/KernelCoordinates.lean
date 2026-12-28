import XuGap.CartesianComplete
import XuGap.WilsonTable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Ordinary polynomial coefficients as linear readings on the evaluation vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev ModeInput (d : ℕ) := ℂ × AngularHilbert d

def sphereInput (d : ℕ) (ω : UnitSphere₃) : ModeInput d := (1,(cartesianModes d).eval ω)

theorem indexedMonomial_real (i : AngleIndex d) (ω : UnitSphere₃) :
    conj (indexedMonomial d i ω) = indexedMonomial d i ω := by
  simp only [indexedMonomial,angleMonomial_apply,map_prod,Complex.conj_ofReal]

theorem monomialReader_exists (i : AngleIndex d) :
    ∃ L : ModeInput d →ₗ[ℂ] ℂ, ∀ ω, L (sphereInput d ω) = indexedMonomial d i ω := by
  let f := indexedMonomial d i
  have hf : f ∈ cartesianSpan d := Submodule.subset_span (mem_range_self i)
  obtain ⟨g,hg⟩ := cartesianModes_complete d f hf
  let c := ∫ x, f x ∂angularProbability
  refine ⟨conj c • LinearMap.fst ℂ ℂ (AngularHilbert d) +
    (innerₛₗ ℂ g).comp (LinearMap.snd ℂ ℂ _),fun ω => ?_⟩
  change conj c * 1 + ⟪g,(cartesianModes d).eval ω⟫_ℂ = f ω
  have a := congrArg conj (hg ω)
  rw [map_add,inner_conj_symm,show conj (f ω) = f ω from indexedMonomial_real i ω] at a
  rw [mul_one]
  exact a.symm

def monomialReader (i : AngleIndex d) : ModeInput d →ₗ[ℂ] ℂ :=
  Classical.choose (monomialReader_exists i)

theorem monomialReader_apply (i : AngleIndex d) (ω : UnitSphere₃) :
    monomialReader i (sphereInput d ω) = indexedMonomial d i ω :=
  Classical.choose_spec (monomialReader_exists i) ω

#print axioms XuGap.indexedMonomial_real
#print axioms XuGap.monomialReader_exists
#print axioms XuGap.monomialReader_apply

end XuGap
